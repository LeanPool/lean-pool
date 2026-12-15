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
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
import LeanPool.TopologyByExample.Spaces.CWManifoldLandmarks
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteChains
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpcRationals
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatCantorIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatHewittStar
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCircle
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OpenNatSierpinskiCircle
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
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
import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples
import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties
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

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard11

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := (TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpcHewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpcHewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.OpenExtension
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpcHewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := (TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := (TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := (TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := (TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := (TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := (TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := (TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := (TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := (WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := (TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := (ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (ℝ) ⊕ (TopologyByExample.OpcHewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := (OnePoint ℚ) × (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (OnePoint ℚ) × (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (OnePoint ℚ) × (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := (CofiniteTopology ℝ) × (OnePoint ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := (WithTopology (ℝ) ⊤) × (OnePoint ℚ)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T0Space (sp63) :=
  propLogic5 _ _ _ Shared03.fact806 Shared01.fact931 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : T1Space (sp63) :=
  propLogic5 _ _ _ Shared03.fact767 Shared01.fact920 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition2 : Nonempty (OnePoint ℚ) := by
  have h6 : Nonempty (OnePoint ℚ) := inferInstance
  exact h6

private theorem condition3 : Nonempty TopologyByExample.RadialPlane := by
  have h8 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h8

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(T2Space (sp63)) :=
  have _h7 : Nonempty (OnePoint ℚ) := condition2
  have _h9 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact807 («conditional_rule.product-t2» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(T25Space (sp63)) :=
  have _h12 : Nonempty (OnePoint ℚ) := condition2
  have _h13 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact772 («conditional_rule.product-urysohn» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp63)) :=
  have _h16 : Nonempty (OnePoint ℚ) := condition2
  have _h17 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact773 («conditional_rule.product-functionally-hausdorff» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(RegularSpace (sp63)) :=
  have _h20 : Nonempty (OnePoint ℚ) := condition2
  have _h21 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact801 («conditional_rule.product-regular» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(CompletelyRegularSpace (sp63)) :=
  have _h24 : Nonempty (OnePoint ℚ) := condition2
  have _h25 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact764 («conditional_rule.product-completely-regular» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(NormalSpace (sp63)) :=
  have _h28 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic28 _ _ Shared03.fact762 («conditional_rule.product-normal-first-factor» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact10 : ¬(CompletelyNormalSpace (sp63)) :=
  have _h31 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic28 _ _ Shared03.fact763 («conditional_rule.product-completely-normal-first-factor» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact11 : ¬(PerfectlyNormalSpace (sp63)) :=
  have _h34 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic28 _ _ Shared03.fact799 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : PreconnectedSpace (sp63) :=
  propLogic5 _ _ _ Shared03.fact766 Shared01.fact912 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(TopologyByExample.PathPreconnectedSpace (sp63)) :=
  have _h39 : Nonempty (OnePoint ℚ) := condition2
  have _h40 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact798 («conditional_rule.product-path-connected» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact13 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(LocallyConnectedSpace (sp63)) :=
  have _h45 : Nonempty (OnePoint ℚ) := condition2
  have _h46 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact795 («conditional_rule.product-locally-connected» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(LocallyPathConnectedSpace (sp63)) :=
  have _h49 : Nonempty (OnePoint ℚ) := condition2
  have _h50 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact792 («conditional_rule.product-locally-path-connected» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact16 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  propLogic167 _ _ _ Shared03.fact752 Shared01.fact930
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic1 _ _ fact18 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  have _h59 : Nonempty (OnePoint ℚ) := condition2
  have _h60 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic97 _ _ _ Shared01.fact899 («conditional_rule.product-strongly-connected» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  have _h63 : Nonempty (OnePoint ℚ) := condition2
  have _h64 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic97 _ _ _ Shared01.fact933 («conditional_rule.product-totally-path-disconnected» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TotallyDisconnectedSpace (sp63)) :=
  have _h67 : Nonempty (OnePoint ℚ) := condition2
  have _h68 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact808 («conditional_rule.product-totally-disconnected» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(TotallySeparatedSpace (sp63)) :=
  have _h71 : Nonempty (OnePoint ℚ) := condition2
  have _h72 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact810 («conditional_rule.product-totally-separated» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(ZeroDimensionalSpace (sp63)) :=
  have _h75 : Nonempty (OnePoint ℚ) := condition2
  have _h76 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact811 («conditional_rule.product-zero-dimensional» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  have _h79 : Nonempty (OnePoint ℚ) := condition2
  have _h80 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact805 («conditional_rule.product-scattered» (X := (OnePoint ℚ)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(DiscreteTopology (sp63)) :=
  have _h83 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic28 _ _ Shared03.fact771 («conditional_rule.product-discrete-first-factor» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  have _h86 : Nonempty (OnePoint ℚ) := condition2
  have _h87 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact756 («conditional_rule.product-metrizable» (X := (OnePoint ℚ)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  have _h90 : Nonempty (OnePoint ℚ) := condition2
  have _h91 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic100 _ _ _ Shared03.fact757 («conditional_rule.product-completely-metrizable» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(TopologyByExample.CountablyMetacompactSpace (sp63)) :=
  have _h94 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared01.fact913 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(CompactSpace (sp63)) :=
  have _h97 : Nonempty (OnePoint ℚ) := condition2
  have _h98 : Nonempty TopologyByExample.RadialPlane := condition3
  propLogic97 _ _ _ Shared01.fact903 («conditional_rule.product-compact» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(ParacompactSpace (sp63)) :=
  have _h101 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared01.fact927 («conditional_rule.product-paracompact-second-factor» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RadialPlane)))

private theorem condition32 : Nonempty (Topology.WithUpper ℕᵒᵈ) := by
  have h106 : Nontrivial ℕᵒᵈ := inferInstanceAs (Nontrivial ℕ)
  let : Nontrivial ℕᵒᵈ := h106
  have h107 : Nonempty ℕᵒᵈ := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h106
    exact (inferInstance))
  let : Nonempty ℕᵒᵈ := h107
  have h105 : Nonempty (Topology.WithUpper ℕᵒᵈ) := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h106
    let h_nonempty := h107
    exact (inferInstance))
  exact h105

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition33 : Nonempty (WithTopology Bool ⊤) := by
  have h110 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h110
  have h109 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h110
    exact (inferInstance))
  exact h109

private theorem condition34 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := by
  have h108 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition32
  let : Nonempty (Topology.WithUpper ℕᵒᵈ) := h108
  have h111 : Nonempty (WithTopology Bool ⊤) := condition33
  let : Nonempty (WithTopology Bool ⊤) := h111
  have h104 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := inferInstance
  exact h104

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : ¬(T0Space (sp58)) :=
  have _h112 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h113 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact652 («conditional_rule.product-t0» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(T1Space (sp58)) :=
  have _h116 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h117 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact654 («conditional_rule.product-t1» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(T2Space (sp58)) :=
  have _h120 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h121 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact655 («conditional_rule.product-t2» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(T25Space (sp58)) :=
  have _h124 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h125 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact664 («conditional_rule.product-urysohn» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  have _h128 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h129 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact626 («conditional_rule.product-functionally-hausdorff» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(RegularSpace (sp58)) :=
  have _h132 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h133 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact647 («conditional_rule.product-regular» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(CompletelyRegularSpace (sp58)) :=
  have _h136 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h137 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact611 («conditional_rule.product-completely-regular» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(NormalSpace (sp58)) :=
  have _h140 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  propLogic28 _ _ Shared03.fact762 («conditional_rule.product-normal-second-factor» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(CompletelyNormalSpace (sp58)) :=
  have _h143 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  propLogic28 _ _ Shared03.fact763 («conditional_rule.product-completely-normal-second-factor» (X
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(PerfectlyNormalSpace (sp58)) :=
  have _h146 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared03.fact646 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : PreconnectedSpace (sp58) :=
  propLogic49 _ _ _ Shared03.fact616 Shared03.fact766 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(TopologyByExample.PathPreconnectedSpace (sp58)) :=
  have _h151 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h152 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact798 («conditional_rule.product-path-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact46 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(LocallyConnectedSpace (sp58)) :=
  have _h157 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h158 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact795 («conditional_rule.product-locally-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(LocallyPathConnectedSpace (sp58)) :=
  have _h161 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h162 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact792 («conditional_rule.product-locally-path-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact49 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic194 _ _ _ Shared03.fact651 Shared03.fact752
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic1 _ _ fact51 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : TopologyByExample.StronglyConnectedSpace (sp58) :=
  propLogic49 _ _ _ Shared03.fact650 Shared03.fact765 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  have _h173 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h174 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact660 («conditional_rule.product-totally-path-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(TotallyDisconnectedSpace (sp58)) :=
  have _h177 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h178 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact658 («conditional_rule.product-totally-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(TotallySeparatedSpace (sp58)) :=
  have _h181 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h182 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact662 («conditional_rule.product-totally-separated» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(ZeroDimensionalSpace (sp58)) :=
  have _h185 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h186 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact666 («conditional_rule.product-zero-dimensional» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  have _h189 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h190 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact648 («conditional_rule.product-scattered» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(DiscreteTopology (sp58)) :=
  have _h193 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared03.fact622 («conditional_rule.product-discrete-first-factor» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  have _h196 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h197 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact638 («conditional_rule.product-metrizable» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  have _h200 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h201 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact601 («conditional_rule.product-completely-metrizable» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : ¬(TopologyByExample.CountablyMetacompactSpace (sp58)) :=
  have _h204 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared03.fact618 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : ¬(CompactSpace (sp58)) :=
  have _h207 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition34
  have _h208 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact594 («conditional_rule.product-compact» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : ¬(ParacompactSpace (sp58)) :=
  have _h211 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared03.fact643 («conditional_rule.product-paracompact-first-factor» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : T0Space (sp66) :=
  propLogic5 _ _ _ Shared03.fact806 Shared01.fact957 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

private theorem condition66 : Nonempty (Topology.WithUpper ℝ) := by
  have h218 : Nontrivial ℝ := inferInstance
  let : Nontrivial ℝ := h218
  have h219 : Nonempty ℝ := (by
    let X := ℝ
    let h_nontrivial := h218
    exact (inferInstance))
  let : Nonempty ℝ := h219
  have h217 : Nonempty (Topology.WithUpper ℝ) := (by
    let X := ℝ
    let h_nontrivial := h218
    let h_nonempty := h219
    exact (inferInstance))
  exact h217

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : ¬(T1Space (sp66)) :=
  have _h216 : Nonempty (OnePoint ℚ) := condition2
  have _h220 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic97 _ _ _ Shared01.fact958 («conditional_rule.product-t1» (X := (OnePoint ℚ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : ¬(T2Space (sp66)) :=
  have _h223 : Nonempty (OnePoint ℚ) := condition2
  have _h224 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact807 («conditional_rule.product-t2» (X := (OnePoint ℚ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(T25Space (sp66)) :=
  have _h227 : Nonempty (OnePoint ℚ) := condition2
  have _h228 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact772 («conditional_rule.product-urysohn» (X := (OnePoint ℚ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp66)) :=
  have _h231 : Nonempty (OnePoint ℚ) := condition2
  have _h232 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact773 («conditional_rule.product-functionally-hausdorff» (X :=
    (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : ¬(RegularSpace (sp66)) :=
  have _h235 : Nonempty (OnePoint ℚ) := condition2
  have _h236 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact801 («conditional_rule.product-regular» (X := (OnePoint ℚ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(CompletelyRegularSpace (sp66)) :=
  have _h239 : Nonempty (OnePoint ℚ) := condition2
  have _h240 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact764 («conditional_rule.product-completely-regular» (X :=
    (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : ¬(NormalSpace (sp66)) :=
  have _h243 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic28 _ _ Shared03.fact762 («conditional_rule.product-normal-first-factor» (X := (OnePoint
    ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(CompletelyNormalSpace (sp66)) :=
  have _h246 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic28 _ _ Shared03.fact763 («conditional_rule.product-completely-normal-first-factor» (X :=
    (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(PerfectlyNormalSpace (sp66)) :=
  have _h249 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic28 _ _ Shared03.fact799 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : PreconnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact766 Shared01.fact943 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  have _h254 : Nonempty (OnePoint ℚ) := condition2
  have _h255 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact798 («conditional_rule.product-path-connected» (X := (OnePoint
    ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact77 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(LocallyConnectedSpace (sp66)) :=
  have _h260 : Nonempty (OnePoint ℚ) := condition2
  have _h261 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact795 («conditional_rule.product-locally-connected» (X := (OnePoint
    ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(LocallyPathConnectedSpace (sp66)) :=
  have _h264 : Nonempty (OnePoint ℚ) := condition2
  have _h265 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact792 («conditional_rule.product-locally-path-connected» (X :=
    (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact80 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic167 _ _ _ Shared03.fact752 Shared01.fact956
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (OnePoint ℚ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic1 _ _ fact82 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : TopologyByExample.StronglyConnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact765 Shared01.fact955 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (OnePoint ℚ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  have _h276 : Nonempty (OnePoint ℚ) := condition2
  have _h277 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic97 _ _ _ Shared01.fact959 («conditional_rule.product-totally-path-disconnected» (X :=
    (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(TotallyDisconnectedSpace (sp66)) :=
  have _h280 : Nonempty (OnePoint ℚ) := condition2
  have _h281 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact808 («conditional_rule.product-totally-disconnected» (X :=
    (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(TotallySeparatedSpace (sp66)) :=
  have _h284 : Nonempty (OnePoint ℚ) := condition2
  have _h285 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact810 («conditional_rule.product-totally-separated» (X := (OnePoint
    ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(ZeroDimensionalSpace (sp66)) :=
  have _h288 : Nonempty (OnePoint ℚ) := condition2
  have _h289 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact811 («conditional_rule.product-zero-dimensional» (X := (OnePoint
    ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  have _h292 : Nonempty (OnePoint ℚ) := condition2
  have _h293 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact805 («conditional_rule.product-scattered» (X := (OnePoint ℚ)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(DiscreteTopology (sp66)) :=
  have _h296 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic28 _ _ Shared03.fact771 («conditional_rule.product-discrete-first-factor» (X :=
    (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  have _h299 : Nonempty (OnePoint ℚ) := condition2
  have _h300 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact756 («conditional_rule.product-metrizable» (X := (OnePoint ℚ)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  have _h303 : Nonempty (OnePoint ℚ) := condition2
  have _h304 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic100 _ _ _ Shared03.fact757 («conditional_rule.product-completely-metrizable» (X :=
    (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(TopologyByExample.CountablyMetacompactSpace (sp66)) :=
  have _h307 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared01.fact944 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : ¬(CompactSpace (sp66)) :=
  have _h310 : Nonempty (OnePoint ℚ) := condition2
  have _h311 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic97 _ _ _ Shared01.fact938 («conditional_rule.product-compact» (X := (OnePoint ℚ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(ParacompactSpace (sp66)) :=
  have _h314 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared01.fact954 («conditional_rule.product-paracompact-second-factor» (X :=
    (OnePoint ℚ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : ¬(T0Space TopologyByExample.OpenNatCantorIndiscrete) :=
    TopologyByExample.OpenNatCantorIndiscrete.not_t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(T1Space TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact96 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(T2Space TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact97 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(T25Space TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact98 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

private theorem fact100 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete :=
    TopologyByExample.OpenNatCantorIndiscrete.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete :=
  propLogic3 _ _ fact100 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
    TopologyByExample.OpenNatCantorIndiscrete.not_biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(Subsingleton TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact102 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic12 _ _ _ fact101 fact103 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(LocallyConnectedSpace TopologyByExample.OpenNatCantorIndiscrete) :=
    TopologyByExample.OpenNatCantorIndiscrete.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(LocallyPathConnectedSpace TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact105 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : ¬(IndiscreteTopology TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic0 _ _ fact106 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.OpenNatCantorIndiscrete)))

private theorem fact108 : ¬(R0Space TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic7 _ _ _ fact100 fact107 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(RegularSpace TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact108 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(CompletelyRegularSpace TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic2 _ _ _ fact101 fact107 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : CompletelyNormalSpace TopologyByExample.OpenNatCantorIndiscrete :=
    TopologyByExample.OpenNatCantorIndiscrete.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : NormalSpace TopologyByExample.OpenNatCantorIndiscrete :=
  propLogic4 _ _ fact111 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
    TopologyByExample.OpenNatCantorIndiscrete.not_countablyMetacompactSpace

private theorem fact114 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact113 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(PerfectlyNormalSpace TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact114 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete :=
  propLogic3 _ _ fact100 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : PreconnectedSpace TopologyByExample.OpenNatCantorIndiscrete :=
  propLogic3 _ _ fact116 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
    TopologyByExample.OpenNatCantorIndiscrete.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic7 _ _ _ fact100 fact118 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact102 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact97 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(TotallyDisconnectedSpace TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact97 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(TotallySeparatedSpace TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact98 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(ZeroDimensionalSpace TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic9 _ _ _ fact117 fact107 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic0 _ _ fact96 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : ¬(DiscreteTopology TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic0 _ _ fact105 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic0 _ _ fact98 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic0 _ _ fact127 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

private theorem fact129 : ¬(CountablyCompactSpace TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic0 _ _ fact114 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(CompactSpace TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic0 _ _ fact129 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(ParacompactSpace TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic1 _ _ fact114 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(T0Space TopologyByExample.OmegaOneTailNovakIndiscrete) :=
    TopologyByExample.OmegaOneTailNovakIndiscrete.not_t0Space

private theorem condition133 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := by
  have h375 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete :=
    TopologyByExample.OmegaOneTailNovakIndiscrete.nonempty
  exact h375

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(T0Space (sp52)) :=
  have _h376 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h377 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact132 («conditional_rule.product-t0» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(T1Space TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact132 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : ¬(T1Space (sp52)) :=
  have _h382 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h383 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact135 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : ¬(T2Space TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact135 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(T2Space (sp52)) :=
  have _h388 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h389 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact137 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : ¬(T25Space TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact137 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : ¬(T25Space (sp52)) :=
  have _h394 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h395 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact139 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete :=
    TopologyByExample.OmegaOneTailNovakIndiscrete.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete :=
  propLogic3 _ _ fact141 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
    TopologyByExample.OmegaOneTailNovakIndiscrete.not_biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(Subsingleton TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact143 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic12 _ _ _ fact142 fact144 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp52)) :=
  have _h404 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h405 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact145 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(RegularSpace TopologyByExample.OmegaOneTailNovakIndiscrete) :=
    TopologyByExample.OmegaOneTailNovakIndiscrete.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(RegularSpace (sp52)) :=
  have _h408 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h409 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact147 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic0 _ _ fact147 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(CompletelyRegularSpace (sp52)) :=
  have _h414 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h415 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact149 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

private theorem fact151 : TopologyByExample.UltraconnectedSpace (sp52) :=
  propLogic49 _ _ _ fact141 Shared01.fact948 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : NormalSpace (sp52) :=
  propLogic3 _ _ fact151 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(CompletelyNormalSpace TopologyByExample.OmegaOneTailNovakIndiscrete)
    := TopologyByExample.OmegaOneTailNovakIndiscrete.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(CompletelyNormalSpace (sp52)) :=
  have _h422 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic28 _ _ fact153 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact153 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(PerfectlyNormalSpace (sp52)) :=
  have _h427 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic28 _ _ fact155 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete :=
  propLogic3 _ _ fact141 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : PreconnectedSpace TopologyByExample.OmegaOneTailNovakIndiscrete :=
  propLogic3 _ _ fact157 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : PreconnectedSpace (sp52) :=
  propLogic49 _ _ _ fact158 Shared01.fact943 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : TopologyByExample.PathPreconnectedSpace (sp52) :=
  propLogic49 _ _ _ fact157 Shared01.fact942 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : TopologyByExample.ArcConnectedSpace (sp52) :=
  propLogic130 _ _ _ _ fact141 Shared01.fact936 Shared01.fact959
    («conditional_rule.product-ultraconnected-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(LocallyConnectedSpace TopologyByExample.OmegaOneTailNovakIndiscrete)
    := TopologyByExample.OmegaOneTailNovakIndiscrete.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(LocallyConnectedSpace (sp52)) :=
  have _h440 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h441 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact162 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact162 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(LocallyPathConnectedSpace (sp52)) :=
  have _h446 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h447 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact164 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic0 _ _ fact165 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic194 _ _ _ fact144 Shared01.fact956
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic1 _ _ fact167 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : TopologyByExample.StronglyConnectedSpace (sp52) :=
  propLogic49 _ _ _ fact142 Shared01.fact955 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact135 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  have _h460 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h461 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact170 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact135 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(TotallyDisconnectedSpace (sp52)) :=
  have _h466 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h467 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact172 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact137 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(TotallySeparatedSpace (sp52)) :=
  have _h472 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h473 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact174 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact149 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(ZeroDimensionalSpace (sp52)) :=
  have _h478 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h479 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact176 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic0 _ _ fact132 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  have _h484 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h485 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact178 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic0 _ _ fact162 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(DiscreteTopology (sp52)) :=
  have _h490 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic28 _ _ fact180 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic0 _ _ fact147 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  have _h495 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h496 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact182 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic0 _ _ fact182 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  have _h501 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h502 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact184 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(TopologyByExample.CountablyMetacompactSpace (sp52)) :=
  have _h505 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic28 _ _ Shared01.fact944 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(CompactSpace TopologyByExample.OmegaOneTailNovakIndiscrete) :=
    TopologyByExample.OmegaOneTailNovakIndiscrete.not_compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(CompactSpace (sp52)) :=
  have _h508 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h509 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic68 _ _ _ fact187 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : CountablyCompactSpace TopologyByExample.OmegaOneTailNovakIndiscrete :=
    TopologyByExample.OmegaOneTailNovakIndiscrete.countablyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic10 _ _ _ fact189 fact187 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(ParacompactSpace (sp52)) :=
  have _h514 : Nonempty (Topology.WithUpper ℝ) := condition66
  propLogic28 _ _ fact190 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(T0Space TopologyByExample.OpenNatBernsteinIndiscrete) :=
    TopologyByExample.OpenNatBernsteinIndiscrete.not_t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(T1Space TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact192 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : ¬(T2Space TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact193 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(T25Space TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact194 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete :=
    TopologyByExample.OpenNatBernsteinIndiscrete.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete :=
  propLogic3 _ _ fact196 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
    TopologyByExample.OpenNatBernsteinIndiscrete.not_biconnectedSpace

private theorem fact199 : ¬(Subsingleton TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact198 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic12 _ _ _ fact197 fact199 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(LocallyPathConnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
    TopologyByExample.OpenNatBernsteinIndiscrete.not_locallyPathConnectedSpace

private theorem fact202 : ¬(IndiscreteTopology TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic0 _ _ fact201 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.OpenNatBernsteinIndiscrete)))

private theorem fact203 : ¬(R0Space TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic7 _ _ _ fact196 fact202 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(RegularSpace TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact203 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(CompletelyRegularSpace TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic2 _ _ _ fact197 fact202 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : CompletelyNormalSpace TopologyByExample.OpenNatBernsteinIndiscrete :=
    TopologyByExample.OpenNatBernsteinIndiscrete.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : NormalSpace TopologyByExample.OpenNatBernsteinIndiscrete :=
  propLogic4 _ _ fact206 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
    TopologyByExample.OpenNatBernsteinIndiscrete.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact208 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(PerfectlyNormalSpace TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact209 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete :=
  propLogic3 _ _ fact196 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : PreconnectedSpace TopologyByExample.OpenNatBernsteinIndiscrete :=
  propLogic3 _ _ fact211 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
    TopologyByExample.OpenNatBernsteinIndiscrete.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : LocallyConnectedSpace TopologyByExample.OpenNatBernsteinIndiscrete :=
    TopologyByExample.OpenNatBernsteinIndiscrete.locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic0 _ _ fact201 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact198 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact193 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(TotallyDisconnectedSpace TopologyByExample.OpenNatBernsteinIndiscrete)
    :=
  propLogic1 _ _ fact193 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : ¬(TotallySeparatedSpace TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact194 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : ¬(ZeroDimensionalSpace TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic9 _ _ _ fact214 fact201 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic0 _ _ fact192 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(DiscreteTopology TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic0 _ _ fact220 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic0 _ _ fact194 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic8 _ _ _ fact214 fact201 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : ¬(CountablyCompactSpace TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic0 _ _ fact209 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : ¬(CompactSpace TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic0 _ _ fact225 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : ¬(ParacompactSpace TopologyByExample.OpenNatBernsteinIndiscrete) :=
  propLogic1 _ _ fact209 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.OpenNatBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : ¬(T0Space (sp45)) :=
  propLogic23 _ _ fact96 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

private theorem condition229 : Nonempty TopologyByExample.OpenNatCantorIndiscrete := by
  have h575 : Nonempty TopologyByExample.OpenNatCantorIndiscrete :=
    TopologyByExample.OpenNatCantorIndiscrete.nonempty
  exact h575

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : ¬(T1Space (sp45)) :=
  have _h576 : Nonempty TopologyByExample.OpenNatCantorIndiscrete := condition229
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(T2Space (sp45)) :=
  have _h579 : Nonempty TopologyByExample.OpenNatCantorIndiscrete := condition229
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : ¬(T25Space (sp45)) :=
  propLogic1 _ _ fact231 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  propLogic0 _ _ fact232 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(RegularSpace (sp45)) :=
  have _h586 : Nonempty TopologyByExample.OpenNatCantorIndiscrete := condition229
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(CompletelyRegularSpace (sp45)) :=
  propLogic0 _ _ fact234 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp45)))

private theorem fact236 : TopologyByExample.UltraconnectedSpace (sp45) :=
  propLogic26 _ _ fact100 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : NormalSpace (sp45) :=
  propLogic3 _ _ fact236 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : PreirreducibleSpace (sp45) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

private theorem fact239 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete) :=
  propLogic0 _ _ fact106 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

private theorem fact240 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp45)) :=
  propLogic23 _ _ fact239 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(CompletelyNormalSpace (sp45)) :=
  propLogic2 _ _ _ fact238 fact240 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(PerfectlyNormalSpace (sp45)) :=
  have _h603 : Nonempty TopologyByExample.OpenNatCantorIndiscrete := condition229
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : TopologyByExample.PathPreconnectedSpace (sp45) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact244 : PreconnectedSpace (sp45) :=
  propLogic3 _ _ fact243 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  have _h610 : Nonempty TopologyByExample.OpenNatCantorIndiscrete := condition229
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : LocallyPathConnectedSpace (sp45) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : LocallyConnectedSpace (sp45) :=
  propLogic3 _ _ fact246 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  have _h617 : Nonempty TopologyByExample.OpenNatCantorIndiscrete := condition229
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic223 _ _ _ fact117 fact102 («conditional_rule.closed-extension-biconnected-reflection» (X
    := (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic62 _ _ fact122 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : TopologyByExample.StronglyConnectedSpace (sp45) :=
  propLogic4 _ _ fact238 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic1 _ _ fact230 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : ¬(TotallyDisconnectedSpace (sp45)) :=
  have _h628 : Nonempty TopologyByExample.OpenNatCantorIndiscrete := condition229
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : ¬(TotallySeparatedSpace (sp45)) :=
  have _h631 : Nonempty TopologyByExample.OpenNatCantorIndiscrete := condition229
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(ZeroDimensionalSpace (sp45)) :=
  have _h634 : Nonempty TopologyByExample.OpenNatCantorIndiscrete := condition229
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic23 _ _ fact125 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(DiscreteTopology (sp45)) :=
  propLogic0 _ _ fact255 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic0 _ _ fact231 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic0 _ _ fact258 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp45)))

private theorem fact260 : ¬(CountablyCompactSpace (sp45)) :=
  propLogic23 _ _ fact129 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : ¬(TopologyByExample.CountablyMetacompactSpace (sp45)) :=
  propLogic7 _ _ _ fact236 fact260 (fun _ _ ↦
    «conditional_rule.ultraconnected-countably-metacompact-implies-countably-compact» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : ¬(CompactSpace (sp45)) :=
  propLogic23 _ _ fact130 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.OpenNatCantorIndiscrete)))

private theorem fact263 : ¬(TopologyByExample.CountablyParacompactSpace (sp45)) :=
  propLogic39 _ _ _ fact238 fact260 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : ¬(ParacompactSpace (sp45)) :=
  propLogic1 _ _ fact263 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(T0Space TopologyByExample.OpenNatIndiscreteLoopCube) :=
    TopologyByExample.OpenNatIndiscreteLoopCube.not_t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : ¬(T1Space TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic1 _ _ fact265 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : LocallyPathConnectedSpace TopologyByExample.OpenNatIndiscreteLoopCube :=
    TopologyByExample.OpenNatIndiscreteLoopCube.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) :=
    TopologyByExample.OpenNatIndiscreteLoopCube.not_locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(T2Space TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic10 _ _ _ fact267 fact268 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(T25Space TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic1 _ _ fact269 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic0 _ _ fact270 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube :=
    TopologyByExample.OpenNatIndiscreteLoopCube.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube :=
    TopologyByExample.OpenNatIndiscreteLoopCube.arcConnectedSpace

private theorem fact274 : ¬(IndiscreteTopology TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic66 _ _ _ fact273 fact268 (fun _ _ ↦
    «conditional_rule.indiscrete-arc-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(R0Space TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic7 _ _ _ fact272 fact274 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(RegularSpace TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic1 _ _ fact275 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube :=
  propLogic3 _ _ fact272 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(CompletelyRegularSpace TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic2 _ _ _ fact277 fact274 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : NormalSpace TopologyByExample.OpenNatIndiscreteLoopCube :=
  propLogic3 _ _ fact272 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(CompletelyNormalSpace TopologyByExample.OpenNatIndiscreteLoopCube) :=
    TopologyByExample.OpenNatIndiscreteLoopCube.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(PerfectlyNormalSpace TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic1 _ _ fact280 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube :=
  propLogic3 _ _ fact272 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : PreconnectedSpace TopologyByExample.OpenNatIndiscreteLoopCube :=
  propLogic3 _ _ fact282 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : LocallyConnectedSpace TopologyByExample.OpenNatIndiscreteLoopCube :=
  propLogic3 _ _ fact267 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic196 _ _ _ fact265 fact280 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic1 _ _ fact285 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic1 _ _ fact266 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(TotallyDisconnectedSpace TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic1 _ _ fact266 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(TotallySeparatedSpace TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic1 _ _ fact269 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(ZeroDimensionalSpace TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic9 _ _ _ fact284 fact281 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic0 _ _ fact265 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(DiscreteTopology TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic0 _ _ fact268 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic0 _ _ fact269 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic0 _ _ fact293 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) :=
    TopologyByExample.OpenNatIndiscreteLoopCube.not_countablyMetacompactSpace

private theorem fact296 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic1 _ _ fact295 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

private theorem fact297 : ¬(CountablyCompactSpace TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic0 _ _ fact296 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(CompactSpace TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic0 _ _ fact297 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(ParacompactSpace TopologyByExample.OpenNatIndiscreteLoopCube) :=
  propLogic1 _ _ fact296 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.OpenNatIndiscreteLoopCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : T0Space TopologyByExample.OpenNatHewittStar :=
    TopologyByExample.OpenNatHewittStar.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OpenNatHewittStar := TopologyByExample.OpenNatHewittStar.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact302 : ∀ s : Set TopologyByExample.OpenNatHewittStar, s.Infinite → ∃ x, AccPt x
    (𝓟 s) :=
  propLogic3 _ _ fact301 (fun _ ↦ «conditional_rule.ultraconnected-implies-limit-point-compact» (X
    := (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpenNatHewittStar) :=
    TopologyByExample.OpenNatHewittStar.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OpenNatHewittStar) :=
  propLogic1 _ _ fact303 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : ¬(CountablyCompactSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic0 _ _ fact304 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : ¬(T1Space TopologyByExample.OpenNatHewittStar) :=
  propLogic10 _ _ _ fact302 fact305 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.OpenNatHewittStar)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : LocallyPathConnectedSpace TopologyByExample.OpenNatHewittStar :=
    TopologyByExample.OpenNatHewittStar.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatHewittStar) :=
    TopologyByExample.OpenNatHewittStar.not_locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(T2Space TopologyByExample.OpenNatHewittStar) :=
  propLogic10 _ _ _ fact307 fact308 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(T25Space TopologyByExample.OpenNatHewittStar) :=
  propLogic1 _ _ fact309 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpenNatHewittStar) :=
  propLogic0 _ _ fact310 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(RegularSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic12 _ _ _ fact300 fact310 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatHewittStar :=
  propLogic3 _ _ fact301 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : TopologyByExample.ArcConnectedSpace TopologyByExample.OpenNatHewittStar
    := TopologyByExample.OpenNatHewittStar.arcConnectedSpace

private theorem fact315 : ¬(IndiscreteTopology TopologyByExample.OpenNatHewittStar) :=
  propLogic66 _ _ _ fact314 fact308 (fun _ _ ↦
    «conditional_rule.indiscrete-arc-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : ¬(CompletelyRegularSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic2 _ _ _ fact313 fact315 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : NormalSpace TopologyByExample.OpenNatHewittStar :=
  propLogic3 _ _ fact301 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : ¬(CompletelyNormalSpace TopologyByExample.OpenNatHewittStar) :=
    TopologyByExample.OpenNatHewittStar.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(PerfectlyNormalSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic1 _ _ fact318 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatHewittStar :=
  propLogic3 _ _ fact301 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : PreconnectedSpace TopologyByExample.OpenNatHewittStar :=
  propLogic3 _ _ fact320 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : LocallyConnectedSpace TopologyByExample.OpenNatHewittStar :=
  propLogic3 _ _ fact307 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatHewittStar) :=
  propLogic103 _ _ _ _ _ fact300 fact317 fact322 fact318 (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-completely-normal» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatHewittStar) :=
  propLogic247 _ _ _ _ fact301 fact323 fact318 (fun _ _ h3 ↦
    «conditional_rule.ultraconnected-biconnected-not-dispersion-implies-completely-normal» (X :=
    (TopologyByExample.OpenNatHewittStar)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(DiscreteTopology TopologyByExample.OpenNatHewittStar) :=
  propLogic0 _ _ fact308 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatHewittStar) :=
  propLogic10 _ _ _ fact307 fact325 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : ¬(TotallyDisconnectedSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic27 _ _ _ fact322 fact325 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(TotallySeparatedSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic1 _ _ fact309 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(ZeroDimensionalSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic9 _ _ _ fact322 fact319 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.OpenNatHewittStar)))

private theorem fact330 : ¬(Subsingleton TopologyByExample.OpenNatHewittStar) :=
  propLogic1 _ _ fact325 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic11 _ _ _ fact314 fact330 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic0 _ _ fact309 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpenNatHewittStar) :=
  propLogic0 _ _ fact332 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(CompactSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic0 _ _ fact305 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(ParacompactSpace TopologyByExample.OpenNatHewittStar) :=
  propLogic1 _ _ fact304 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.OpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(T0Space TopologyByExample.OpenNatIndiscreteLoopCircle) :=
    TopologyByExample.OpenNatIndiscreteLoopCircle.not_t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(T1Space TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact336 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : LocallyPathConnectedSpace TopologyByExample.OpenNatIndiscreteLoopCircle
    := TopologyByExample.OpenNatIndiscreteLoopCircle.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
    TopologyByExample.OpenNatIndiscreteLoopCircle.not_locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(T2Space TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic10 _ _ _ fact338 fact339 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(T25Space TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact340 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic0 _ _ fact341 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

private theorem fact343 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle :=
    TopologyByExample.OpenNatIndiscreteLoopCircle.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle :=
    TopologyByExample.OpenNatIndiscreteLoopCircle.arcConnectedSpace

private theorem fact345 : ¬(IndiscreteTopology TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic66 _ _ _ fact344 fact339 (fun _ _ ↦
    «conditional_rule.indiscrete-arc-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

private theorem fact346 : ¬(R0Space TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic7 _ _ _ fact343 fact345 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(RegularSpace TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact346 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle :=
  propLogic3 _ _ fact343 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(CompletelyRegularSpace TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic2 _ _ _ fact348 fact345 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : CompletelyNormalSpace TopologyByExample.OpenNatIndiscreteLoopCircle :=
    TopologyByExample.OpenNatIndiscreteLoopCircle.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : NormalSpace TopologyByExample.OpenNatIndiscreteLoopCircle :=
  propLogic4 _ _ fact350 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
    TopologyByExample.OpenNatIndiscreteLoopCircle.not_countablyMetacompactSpace

private theorem fact353 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact352 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : ¬(PerfectlyNormalSpace TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact353 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle :=
  propLogic3 _ _ fact343 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : PreconnectedSpace TopologyByExample.OpenNatIndiscreteLoopCircle :=
  propLogic3 _ _ fact355 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : LocallyConnectedSpace TopologyByExample.OpenNatIndiscreteLoopCircle :=
  propLogic3 _ _ fact338 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : ¬(DiscreteTopology TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic0 _ _ fact339 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

private theorem fact359 : ¬(Subsingleton TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact358 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic66 _ _ _ fact344 fact359 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic196 _ _ _ fact336 fact345 (fun _ h2 ↦
    «conditional_rule.dispersion-point-not-t0-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact337 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact337 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(TotallySeparatedSpace TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact340 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(ZeroDimensionalSpace TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact349 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic0 _ _ fact336 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic0 _ _ fact340 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic0 _ _ fact367 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

private theorem fact369 : ¬(CountablyCompactSpace TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic0 _ _ fact353 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(CompactSpace TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic0 _ _ fact369 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(ParacompactSpace TopologyByExample.OpenNatIndiscreteLoopCircle) :=
  propLogic1 _ _ fact353 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.OpenNatIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : T0Space TopologyByExample.OpenNatSierpinskiCircle :=
    TopologyByExample.OpenNatSierpinskiCircle.t0Space

private theorem fact373 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle :=
    TopologyByExample.OpenNatSierpinskiCircle.ultraconnectedSpace

private theorem fact374 : ∀ s : Set TopologyByExample.OpenNatSierpinskiCircle, s.Infinite → ∃ x,
    AccPt x (𝓟 s) :=
  propLogic3 _ _ fact373 (fun _ ↦ «conditional_rule.ultraconnected-implies-limit-point-compact» (X
    := (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpenNatSierpinskiCircle) :=
    TopologyByExample.OpenNatSierpinskiCircle.not_countablyMetacompactSpace

private theorem fact376 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic1 _ _ fact375 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

private theorem fact377 : ¬(CountablyCompactSpace TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic0 _ _ fact376 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(T1Space TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic10 _ _ _ fact374 fact377 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : LocallyPathConnectedSpace TopologyByExample.OpenNatSierpinskiCircle :=
    TopologyByExample.OpenNatSierpinskiCircle.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle) :=
    TopologyByExample.OpenNatSierpinskiCircle.not_locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(T2Space TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic10 _ _ _ fact379 fact380 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(T25Space TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic1 _ _ fact381 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic0 _ _ fact382 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(RegularSpace TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic12 _ _ _ fact372 fact382 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle :=
  propLogic3 _ _ fact373 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle :=
    TopologyByExample.OpenNatSierpinskiCircle.arcConnectedSpace

private theorem fact387 : ¬(IndiscreteTopology TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic66 _ _ _ fact386 fact380 (fun _ _ ↦
    «conditional_rule.indiscrete-arc-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(CompletelyRegularSpace TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic2 _ _ _ fact385 fact387 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : CompletelyNormalSpace TopologyByExample.OpenNatSierpinskiCircle :=
    TopologyByExample.OpenNatSierpinskiCircle.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : NormalSpace TopologyByExample.OpenNatSierpinskiCircle :=
  propLogic4 _ _ fact389 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(PerfectlyNormalSpace TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic1 _ _ fact376 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle :=
  propLogic3 _ _ fact373 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : PreconnectedSpace TopologyByExample.OpenNatSierpinskiCircle :=
  propLogic3 _ _ fact392 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : LocallyConnectedSpace TopologyByExample.OpenNatSierpinskiCircle :=
  propLogic3 _ _ fact379 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : ¬(DiscreteTopology TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic0 _ _ fact380 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(Subsingleton TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic1 _ _ fact395 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic66 _ _ _ fact386 fact396 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic103 _ _ _ _ _ fact372 fact390 fact394 fact375 (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-countably-metacompact»
    (X := (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic10 _ _ _ fact379 fact395 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : ¬(TotallyDisconnectedSpace TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic27 _ _ _ fact394 fact395 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : ¬(TotallySeparatedSpace TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic1 _ _ fact381 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(ZeroDimensionalSpace TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic1 _ _ fact388 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic11 _ _ _ fact386 fact396 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic0 _ _ fact381 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic0 _ _ fact404 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(CompactSpace TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic0 _ _ fact377 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : ¬(ParacompactSpace TopologyByExample.OpenNatSierpinskiCircle) :=
  propLogic1 _ _ fact376 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.OpenNatSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : ¬(T0Space (sp35)) :=
  propLogic179 _ _ fact132 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(T1Space (sp35)) :=
  propLogic179 _ _ fact135 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(T2Space (sp35)) :=
  propLogic179 _ _ fact137 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(T25Space (sp35)) :=
  propLogic179 _ _ fact139 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic179 _ _ fact145 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(RegularSpace (sp35)) :=
  propLogic179 _ _ fact147 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(CompletelyRegularSpace (sp35)) :=
  propLogic179 _ _ fact149 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : NormalSpace TopologyByExample.OmegaOneTailNovakIndiscrete :=
  propLogic3 _ _ fact141 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : NormalSpace (sp35) :=
  propLogic178 _ _ fact415 fact415 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic179 _ _ fact153 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic179 _ _ fact155 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(PreconnectedSpace (sp35)) :=
  have _h907 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h908 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  have _h911 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h912 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic0 _ _ fact420 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(LocallyConnectedSpace (sp35)) :=
  propLogic179 _ _ fact162 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic179 _ _ fact164 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
    TopologyByExample.OmegaOneTailNovakIndiscrete.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic7 _ _ _ fact141 fact424 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic179 _ _ fact425 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic0 _ _ fact419 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact427 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  have _h929 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  have _h930 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic179 _ _ fact170 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic179 _ _ fact172 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic179 _ _ fact174 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic179 _ _ fact176 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic179 _ _ fact178 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(DiscreteTopology (sp35)) :=
  propLogic179 _ _ fact180 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic179 _ _ fact182 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic179 _ _ fact184 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

private theorem fact438 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete :=
  propLogic4 _ _ fact189 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete :=
  propLogic3 _ _ fact438 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic178 _ _ fact439 fact439 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : ¬(CompactSpace (sp35)) :=
  propLogic179 _ _ fact187 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(ParacompactSpace (sp35)) :=
  propLogic179 _ _ fact190 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : T0Space TopologyByExample.OmegaOneTailNovak :=
    TopologyByExample.OmegaOneTailNovak.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : T0Space (sp44) :=
  propLogic178 _ _ fact443 fact443 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailNovak := TopologyByExample.OmegaOneTailNovak.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(CompactSpace TopologyByExample.OmegaOneTailNovak) :=
    TopologyByExample.OmegaOneTailNovak.not_compactSpace

private theorem fact447 : ¬(TopologyByExample.HasClosedPoint TopologyByExample.OmegaOneTailNovak) :=
  propLogic7 _ _ _ fact445 fact446 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

private theorem condition448 : Nonempty TopologyByExample.OmegaOneTailNovak := by
  have h964 : Nonempty TopologyByExample.OmegaOneTailNovak :=
    TopologyByExample.OmegaOneTailNovak.nonempty
  exact h964

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(T1Space TopologyByExample.OmegaOneTailNovak) :=
  have _h965 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  propLogic1 _ _ fact447 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(T1Space (sp44)) :=
  propLogic179 _ _ fact449 («conditional_rule.sum-t1» (X := (TopologyByExample.OmegaOneTailNovak))
    (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailNovak :=
  propLogic3 _ _ fact445 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailNovak) :=
    TopologyByExample.OmegaOneTailNovak.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(T2Space TopologyByExample.OmegaOneTailNovak) :=
  propLogic10 _ _ _ fact451 fact452 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(T2Space (sp44)) :=
  propLogic179 _ _ fact453 («conditional_rule.sum-t2» (X := (TopologyByExample.OmegaOneTailNovak))
    (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(T25Space TopologyByExample.OmegaOneTailNovak) :=
  propLogic1 _ _ fact453 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : ¬(T25Space (sp44)) :=
  propLogic179 _ _ fact455 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailNovak :=
  propLogic3 _ _ fact445 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailNovak) :=
    TopologyByExample.OmegaOneTailNovak.not_biconnectedSpace

private theorem fact459 : ¬(Subsingleton TopologyByExample.OmegaOneTailNovak) :=
  propLogic1 _ _ fact458 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailNovak) :=
  propLogic12 _ _ _ fact457 fact459 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  propLogic179 _ _ fact460 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

private theorem fact462 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailNovak) :=
  propLogic1 _ _ fact446 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

private theorem fact463 : ¬(R0Space TopologyByExample.OmegaOneTailNovak) :=
  propLogic7 _ _ _ fact445 fact462 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : ¬(RegularSpace TopologyByExample.OmegaOneTailNovak) :=
  propLogic1 _ _ fact463 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : ¬(RegularSpace (sp44)) :=
  propLogic179 _ _ fact464 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailNovak) :=
  propLogic2 _ _ _ fact457 fact462 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic179 _ _ fact466 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : NormalSpace TopologyByExample.OmegaOneTailNovak :=
  propLogic3 _ _ fact445 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : NormalSpace (sp44) :=
  propLogic178 _ _ fact468 fact468 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : ¬(CompletelyNormalSpace TopologyByExample.OmegaOneTailNovak) :=
    TopologyByExample.OmegaOneTailNovak.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic179 _ _ fact470 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailNovak) :=
  propLogic1 _ _ fact470 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic179 _ _ fact472 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : ¬(PreconnectedSpace (sp44)) :=
  have _h1009 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1010 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOneTailNovak))
    (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(TopologyByExample.PathPreconnectedSpace (sp44)) :=
  have _h1013 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1014 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(TopologyByExample.ArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact475 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : ¬(LocallyConnectedSpace TopologyByExample.OmegaOneTailNovak) :=
    TopologyByExample.OmegaOneTailNovak.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : ¬(LocallyConnectedSpace (sp44)) :=
  propLogic179 _ _ fact477 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(LocallyPathConnectedSpace TopologyByExample.OmegaOneTailNovak) :=
  propLogic1 _ _ fact477 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(LocallyPathConnectedSpace (sp44)) :=
  propLogic179 _ _ fact479 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailNovak) :=
  propLogic7 _ _ _ fact445 fact452 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic179 _ _ fact481 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic0 _ _ fact474 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact483 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  have _h1033 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1034 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailNovak) :=
  propLogic48 _ _ _ fact451 fact459 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic179 _ _ fact486 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : ¬(TotallyDisconnectedSpace TopologyByExample.OmegaOneTailNovak) :=
  propLogic1 _ _ fact449 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic179 _ _ fact488 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailNovak) :=
  propLogic1 _ _ fact453 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic179 _ _ fact490 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailNovak) :=
  propLogic1 _ _ fact466 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : ¬(ZeroDimensionalSpace (sp44)) :=
  propLogic179 _ _ fact492 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.OmegaOneTailNovak)
    := TopologyByExample.OmegaOneTailNovak.not_scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  propLogic179 _ _ fact494 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailNovak) :=
  propLogic0 _ _ fact477 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(DiscreteTopology (sp44)) :=
  propLogic179 _ _ fact496 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.OmegaOneTailNovak) :=
  propLogic0 _ _ fact472 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic179 _ _ fact498 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailNovak) :=
  propLogic0 _ _ fact498 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic179 _ _ fact500 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

private theorem fact502 : CountablyCompactSpace TopologyByExample.OmegaOneTailNovak :=
    TopologyByExample.OmegaOneTailNovak.countablyCompactSpace

private theorem fact503 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailNovak :=
  propLogic4 _ _ fact502 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailNovak :=
  propLogic3 _ _ fact503 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic178 _ _ fact504 fact504 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(CompactSpace (sp44)) :=
  propLogic179 _ _ fact446 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailNovak) :=
  propLogic10 _ _ _ fact502 fact446 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(ParacompactSpace (sp44)) :=
  propLogic179 _ _ fact507 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(T0Space TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
    TopologyByExample.OmegaOneTailRationalsIndiscrete.not_t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(T0Space (sp32)) :=
  propLogic179 _ _ fact509 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(T1Space TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic1 _ _ fact509 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(T1Space (sp32)) :=
  propLogic179 _ _ fact511 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(T2Space TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic1 _ _ fact511 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : ¬(T2Space (sp32)) :=
  propLogic179 _ _ fact513 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : ¬(T25Space TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic1 _ _ fact513 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : ¬(T25Space (sp32)) :=
  propLogic179 _ _ fact515 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

private theorem fact517 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete :=
    TopologyByExample.OmegaOneTailRationalsIndiscrete.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete :=
  propLogic3 _ _ fact517 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
    TopologyByExample.OmegaOneTailRationalsIndiscrete.not_biconnectedSpace

private theorem fact520 : ¬(Subsingleton TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic1 _ _ fact519 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic12 _ _ _ fact518 fact520 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  propLogic179 _ _ fact521 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(RegularSpace TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
    TopologyByExample.OmegaOneTailRationalsIndiscrete.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : ¬(RegularSpace (sp32)) :=
  propLogic179 _ _ fact523 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic0 _ _ fact523 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic179 _ _ fact525 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : CompletelyNormalSpace TopologyByExample.OmegaOneTailRationalsIndiscrete
    := TopologyByExample.OmegaOneTailRationalsIndiscrete.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : NormalSpace TopologyByExample.OmegaOneTailRationalsIndiscrete :=
  propLogic4 _ _ fact527 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : NormalSpace (sp32) :=
  propLogic178 _ _ fact528 fact528 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : CompletelyNormalSpace (sp32) :=
  propLogic178 _ _ fact527 fact527 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : ¬(R0Space TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic27 _ _ _ fact528 fact525 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : ¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic0 _ _ fact531 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic179 _ _ fact532 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition534 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := by
  have h1119 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete :=
    TopologyByExample.OmegaOneTailRationalsIndiscrete.nonempty
  exact h1119

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(PreconnectedSpace (sp32)) :=
  have _h1120 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  have _h1121 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  have _h1124 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  have _h1125 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic0 _ _ fact536 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(LocallyConnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
    TopologyByExample.OmegaOneTailRationalsIndiscrete.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(LocallyConnectedSpace (sp32)) :=
  propLogic179 _ _ fact538 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic1 _ _ fact538 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic179 _ _ fact540 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
    TopologyByExample.OmegaOneTailRationalsIndiscrete.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic7 _ _ _ fact517 fact542 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic179 _ _ fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  propLogic0 _ _ fact535 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact545 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  have _h1144 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  have _h1145 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic1 _ _ fact511 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic179 _ _ fact548 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic1 _ _ fact511 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic179 _ _ fact550 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic1 _ _ fact513 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic179 _ _ fact552 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic1 _ _ fact525 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic179 _ _ fact554 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic0 _ _ fact509 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic179 _ _ fact556 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic0 _ _ fact538 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : ¬(DiscreteTopology (sp32)) :=
  propLogic179 _ _ fact558 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic0 _ _ fact523 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic179 _ _ fact560 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic0 _ _ fact560 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic179 _ _ fact562 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

private theorem fact564 : CountablyCompactSpace TopologyByExample.OmegaOneTailRationalsIndiscrete
    := TopologyByExample.OmegaOneTailRationalsIndiscrete.countablyCompactSpace

private theorem fact565 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete :=
  propLogic4 _ _ fact564 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete :=
  propLogic3 _ _ fact565 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic178 _ _ fact566 fact566 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(CompactSpace TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
    TopologyByExample.OmegaOneTailRationalsIndiscrete.not_compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(CompactSpace (sp32)) :=
  propLogic179 _ _ fact568 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic10 _ _ _ fact564 fact568 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(ParacompactSpace (sp32)) :=
  propLogic179 _ _ fact570 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(T0Space (sp48)) :=
  propLogic107 _ _ fact132 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(T1Space (sp48)) :=
  propLogic107 _ _ fact135 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(T2Space (sp48)) :=
  propLogic32 _ _ fact137 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(T25Space (sp48)) :=
  propLogic107 _ _ fact139 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic107 _ _ fact145 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(RegularSpace (sp48)) :=
  propLogic32 _ _ fact147 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(CompletelyRegularSpace (sp48)) :=
  propLogic107 _ _ fact149 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : NormalSpace (sp48) :=
  propLogic80 _ _ _ fact415 fact438 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic32 _ _ fact153 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic13 _ _ fact155 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : PreconnectedSpace (sp48) :=
  propLogic3 _ _ fact582 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : TopologyByExample.ArcConnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(LocallyConnectedSpace (sp48)) :=
  propLogic32 _ _ fact162 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(LocallyPathConnectedSpace (sp48)) :=
  propLogic32 _ _ fact164 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic0 _ _ fact586 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  have _h1224 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact588 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  have _h1229 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic1 _ _ fact573 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic1 _ _ fact573 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic1 _ _ fact574 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(ZeroDimensionalSpace (sp48)) :=
  have _h1238 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  have _h1241 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic32 _ _ fact182 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact596 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic32 _ _ fact184 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : TopologyByExample.CountablyMetacompactSpace (sp48) :=
  propLogic105 _ _ fact439 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : ¬(CompactSpace (sp48)) :=
  propLogic32 _ _ fact187 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : ¬(ParacompactSpace (sp48)) :=
  propLogic13 _ _ fact190 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : T0Space (sp56) :=
  propLogic105 _ _ fact443 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(T1Space (sp56)) :=
  propLogic107 _ _ fact449 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(T2Space (sp56)) :=
  propLogic32 _ _ fact453 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : ¬(T25Space (sp56)) :=
  propLogic107 _ _ fact455 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic107 _ _ fact460 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : ¬(RegularSpace (sp56)) :=
  propLogic32 _ _ fact464 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : ¬(CompletelyRegularSpace (sp56)) :=
  propLogic107 _ _ fact466 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : NormalSpace (sp56) :=
  propLogic80 _ _ _ fact468 fact503 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(CompletelyNormalSpace (sp56)) :=
  propLogic32 _ _ fact470 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic13 _ _ fact472 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : TopologyByExample.PathPreconnectedSpace (sp56) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : PreconnectedSpace (sp56) :=
  propLogic3 _ _ fact612 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : TopologyByExample.ArcConnectedSpace (sp56) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(LocallyConnectedSpace (sp56)) :=
  propLogic32 _ _ fact477 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(LocallyPathConnectedSpace (sp56)) :=
  propLogic32 _ _ fact479 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact616 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  have _h1288 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic1 _ _ fact618 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  have _h1293 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic1 _ _ fact603 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic1 _ _ fact603 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic1 _ _ fact604 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : ¬(ZeroDimensionalSpace (sp56)) :=
  have _h1302 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  have _h1305 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic32 _ _ fact498 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(DiscreteTopology (sp56)) :=
  propLogic0 _ _ fact626 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic32 _ _ fact500 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic105 _ _ fact504 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(CompactSpace (sp56)) :=
  propLogic32 _ _ fact446 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(ParacompactSpace (sp56)) :=
  propLogic13 _ _ fact507 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(T0Space (sp34)) :=
  propLogic179 _ _ Shared01.fact622 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(T1Space (sp34)) :=
  propLogic179 _ _ Shared01.fact624 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(T2Space TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic1 _ _ Shared01.fact624 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : ¬(T2Space (sp34)) :=
  propLogic179 _ _ fact634 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(T25Space TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic1 _ _ fact634 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(T25Space (sp34)) :=
  propLogic179 _ _ fact636 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete :=
  propLogic3 _ _ Shared01.fact611 (fun _ ↦
    «conditional_rule.ultraconnected-implies-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

private theorem fact639 : ¬(Subsingleton TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic1 _ _ Shared01.fact606 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X
    := (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic12 _ _ _ fact638 fact639 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  propLogic179 _ _ fact640 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(RegularSpace (sp34)) :=
  propLogic179 _ _ Shared01.fact609 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic179 _ _ Shared01.fact610 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : NormalSpace (sp34) :=
  propLogic178 _ _ Shared01.fact619 Shared01.fact619 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(CompletelyNormalSpace (sp34)) :=
  propLogic179 _ _ Shared01.fact608 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic179 _ _ Shared01.fact621 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

private theorem condition647 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := by
  have h1350 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.nonempty
  exact h1350

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(PreconnectedSpace (sp34)) :=
  have _h1351 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h1352 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  have _h1355 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h1356 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic0 _ _ fact649 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : LocallyConnectedSpace (sp34) :=
  propLogic178 _ _ Shared01.fact617 Shared01.fact617 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : ¬(LocallyPathConnectedSpace (sp34)) :=
  propLogic179 _ _ Shared01.fact618 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic0 _ _ Shared01.fact618 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic179 _ _ fact653 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic0 _ _ fact648 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic8 _ _ _ fact651 fact649 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  have _h1373 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h1374 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic1 _ _ Shared01.fact624 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1»
    (X := (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic179 _ _ fact658 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic179 _ _ Shared01.fact625 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic1 _ _ fact634 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic179 _ _ fact661 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic9 _ _ _ Shared01.fact617 Shared01.fact618 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic179 _ _ fact663 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic179 _ _ Shared01.fact623 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic0 _ _ Shared01.fact609 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic0 _ _ fact666 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(DiscreteTopology (sp34)) :=
  propLogic179 _ _ fact667 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic179 _ _ fact666 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic8 _ _ _ Shared01.fact617 Shared01.fact618 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic179 _ _ fact670 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : TopologyByExample.CountablyMetacompactSpace (sp34) :=
  propLogic178 _ _ Shared01.fact616 Shared01.fact616 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : ¬(CompactSpace (sp34)) :=
  propLogic179 _ _ Shared01.fact607 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : ¬(ParacompactSpace (sp34)) :=
  propLogic179 _ _ Shared01.fact620 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(T0Space (sp47)) :=
  propLogic107 _ _ Shared01.fact622 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(T0Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 fact675 («conditional_rule.wedge-t0» (X
    := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(T1Space (sp47)) :=
  propLogic107 _ _ Shared01.fact624 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(T1Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 fact677 («conditional_rule.wedge-t1» (X
    := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : ¬(T2Space (sp47)) :=
  propLogic32 _ _ fact634 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(T2Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 fact679 («conditional_rule.wedge-t2» (X
    := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(T25Space (sp47)) :=
  propLogic107 _ _ fact636 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(T25Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 fact681
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic107 _ _ fact640 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 fact683
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(RegularSpace (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared01.fact1078
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared01.fact1068
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : NormalSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared03.fact363 Shared01.fact1075
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(CompletelyNormalSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared01.fact1067
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : PreconnectedSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared03.fact351 Shared01.fact1070
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : ¬(TopologyByExample.PathPreconnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : LocallyConnectedSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact178 Shared01.fact1073
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  have _h1455 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact696 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition698 : Nontrivial (OnePoint TopologyByExample.LongRay) := by
  have h1458 : Nontrivial (OnePoint TopologyByExample.LongRay) := inferInstance
  exact h1458

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  have _h1459 : Nontrivial (OnePoint TopologyByExample.LongRay) := condition698
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared03.fact351 Shared01.fact1070
    fact697 («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact699 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint TopologyByExample.LongRay))
    (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(DiscreteTopology (sp12)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared00.fact158 Shared01.fact1071
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(CompactSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared01.fact1066
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.LongRay)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(ParacompactSpace (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact1072 Shared01.fact1076
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : TopologyByExample.ArcConnectedSpace (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic0 _ _ Shared01.fact1074 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  have _h1492 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic1 _ _ fact677 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic1 _ _ fact677 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact679 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(ZeroDimensionalSpace (sp47)) :=
  have _h1501 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  have _h1504 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic32 _ _ fact666 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact721 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic32 _ _ fact670 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : T0Space TopologyByExample.OmegaOneTailOpenNatHewittStar :=
    TopologyByExample.OmegaOneTailOpenNatHewittStar.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : T0Space (sp33) :=
  propLogic178 _ _ fact724 fact724 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar :=
    TopologyByExample.OmegaOneTailOpenNatHewittStar.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(CompactSpace TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
    TopologyByExample.OmegaOneTailOpenNatHewittStar.not_compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(TopologyByExample.HasClosedPoint
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic7 _ _ _ fact726 fact727 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

private theorem condition729 : Nonempty TopologyByExample.OmegaOneTailOpenNatHewittStar := by
  have h1518 : Nonempty TopologyByExample.OmegaOneTailOpenNatHewittStar :=
    TopologyByExample.OmegaOneTailOpenNatHewittStar.nonempty
  exact h1518

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(T1Space TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  have _h1519 : Nonempty TopologyByExample.OmegaOneTailOpenNatHewittStar := condition729
  propLogic1 _ _ fact728 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : ¬(T1Space (sp33)) :=
  propLogic179 _ _ fact730 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar :=
    TopologyByExample.OmegaOneTailOpenNatHewittStar.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
    TopologyByExample.OmegaOneTailOpenNatHewittStar.not_locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(T2Space TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic10 _ _ _ fact732 fact733 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(T2Space (sp33)) :=
  propLogic179 _ _ fact734 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : ¬(T25Space TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic1 _ _ fact734 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(T25Space (sp33)) :=
  propLogic179 _ _ fact736 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar :=
  propLogic3 _ _ fact726 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
    TopologyByExample.OmegaOneTailOpenNatHewittStar.not_biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(Subsingleton TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic1 _ _ fact739 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic12 _ _ _ fact738 fact740 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  propLogic179 _ _ fact741 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : ¬(RegularSpace TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic12 _ _ _ fact724 fact736 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : ¬(RegularSpace (sp33)) :=
  propLogic179 _ _ fact743 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic1 _ _ fact727 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : ¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic2 _ _ _ fact738 fact745 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic179 _ _ fact746 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : NormalSpace TopologyByExample.OmegaOneTailOpenNatHewittStar :=
  propLogic3 _ _ fact726 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : NormalSpace (sp33) :=
  propLogic178 _ _ fact748 fact748 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(CompletelyNormalSpace TopologyByExample.OmegaOneTailOpenNatHewittStar)
    := TopologyByExample.OmegaOneTailOpenNatHewittStar.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(CompletelyNormalSpace (sp33)) :=
  propLogic179 _ _ fact750 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic1 _ _ fact750 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic179 _ _ fact752 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(PreconnectedSpace (sp33)) :=
  have _h1559 : Nonempty TopologyByExample.OmegaOneTailOpenNatHewittStar := condition729
  have _h1560 : Nonempty TopologyByExample.OmegaOneTailOpenNatHewittStar := condition729
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  have _h1563 : Nonempty TopologyByExample.OmegaOneTailOpenNatHewittStar := condition729
  have _h1564 : Nonempty TopologyByExample.OmegaOneTailOpenNatHewittStar := condition729
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic0 _ _ fact755 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : LocallyConnectedSpace TopologyByExample.OmegaOneTailOpenNatHewittStar :=
  propLogic3 _ _ fact732 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : LocallyConnectedSpace (sp33) :=
  propLogic178 _ _ fact757 fact757 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : LocallyPathConnectedSpace (sp33) :=
  propLogic178 _ _ fact732 fact732 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic179 _ _ fact733 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  propLogic0 _ _ fact754 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic8 _ _ _ fact758 fact755 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  have _h1581 : Nonempty TopologyByExample.OmegaOneTailOpenNatHewittStar := condition729
  have _h1582 : Nonempty TopologyByExample.OmegaOneTailOpenNatHewittStar := condition729
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic0 _ _ fact733 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic10 _ _ _ fact732 fact764 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic179 _ _ fact765 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic27 _ _ _ fact757 fact764 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic179 _ _ fact767 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailOpenNatHewittStar)
    :=
  propLogic1 _ _ fact734 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic179 _ _ fact769 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic9 _ _ _ fact757 fact752 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic179 _ _ fact771 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar :=
    TopologyByExample.OmegaOneTailOpenNatHewittStar.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic11 _ _ _ fact773 fact740 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic179 _ _ fact774 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : ¬(DiscreteTopology (sp33)) :=
  propLogic179 _ _ fact764 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic0 _ _ fact734 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic179 _ _ fact777 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic0 _ _ fact777 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic179 _ _ fact779 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : CountablyCompactSpace TopologyByExample.OmegaOneTailOpenNatHewittStar :=
    TopologyByExample.OmegaOneTailOpenNatHewittStar.countablyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar :=
  propLogic4 _ _ fact781 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar :=
  propLogic3 _ _ fact782 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : TopologyByExample.CountablyMetacompactSpace (sp33) :=
  propLogic178 _ _ fact783 fact783 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ¬(CompactSpace (sp33)) :=
  propLogic179 _ _ fact727 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic10 _ _ _ fact781 fact727 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : ¬(ParacompactSpace (sp33)) :=
  propLogic179 _ _ fact786 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) (Y :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

private theorem condition788 : Nonempty (CofiniteTopology ℕ) := by
  have h1630 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h1630
  have h1629 : Nonempty (CofiniteTopology ℕ) := (by
    let X := ℕ
    let h_infinite := h1630
    exact (inferInstance))
  exact h1629

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : ¬(T0Space (sp53)) :=
  have _h1631 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1632 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic97 _ _ _ fact132 («conditional_rule.product-t0» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(T1Space (sp53)) :=
  have _h1635 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1636 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic97 _ _ _ fact135 («conditional_rule.product-t1» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : ¬(T2Space (sp53)) :=
  have _h1639 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1640 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.product-t2» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(T25Space (sp53)) :=
  have _h1643 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1644 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  have _h1647 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1648 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(RegularSpace (sp53)) :=
  have _h1651 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1652 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : ¬(CompletelyRegularSpace (sp53)) :=
  have _h1655 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1656 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(NormalSpace (sp53)) :=
  have _h1659 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic28 _ _ Shared02.fact179 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(CompletelyNormalSpace (sp53)) :=
  have _h1662 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic28 _ _ Shared02.fact180 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(PerfectlyNormalSpace (sp53)) :=
  have _h1665 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic28 _ _ Shared02.fact201 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : PreconnectedSpace (sp53) :=
  propLogic5 _ _ _ Shared02.fact189 fact158 (fun _ _ ↦ «conditional_rule.product-connected.forward»
    (X := (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  have _h1670 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1671 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact169 («conditional_rule.product-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact800 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(LocallyConnectedSpace (sp53)) :=
  have _h1676 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1677 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic97 _ _ _ fact162 («conditional_rule.product-locally-connected» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(LocallyPathConnectedSpace (sp53)) :=
  have _h1680 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1681 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.product-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact803 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic167 _ _ _ Shared02.fact204 fact144
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact805 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : TopologyByExample.StronglyConnectedSpace (sp53) :=
  propLogic5 _ _ _ Shared02.fact177 fact142 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  have _h1692 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1693 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic97 _ _ _ fact170 («conditional_rule.product-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(TotallyDisconnectedSpace (sp53)) :=
  have _h1696 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1697 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(TotallySeparatedSpace (sp53)) :=
  have _h1700 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1701 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(ZeroDimensionalSpace (sp53)) :=
  have _h1704 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1705 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  have _h1708 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1709 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : ¬(DiscreteTopology (sp53)) :=
  have _h1712 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic28 _ _ Shared02.fact192 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  have _h1715 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1716 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.product-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  have _h1719 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1720 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : TopologyByExample.CountablyMetacompactSpace (sp53) :=
  propLogic99 _ _ _ _ _ Shared02.fact172 fact439
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(CompactSpace (sp53)) :=
  have _h1725 : Nonempty (CofiniteTopology ℕ) := condition788
  have _h1726 : Nonempty TopologyByExample.OmegaOneTailNovakIndiscrete := condition133
  propLogic97 _ _ _ fact187 («conditional_rule.product-compact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : ¬(ParacompactSpace (sp53)) :=
  have _h1729 : Nonempty (CofiniteTopology ℕ) := condition788
  propLogic28 _ _ fact190 («conditional_rule.product-paracompact-second-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : T0Space TopologyByExample.OpcHewittCondensedComb :=
  propLogic14 _ _ Shared03.fact741 («conditional_rule.one-point-compactification-t0» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : T0Space (sp30) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact839 fact819
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : T1Space TopologyByExample.OpcHewittCondensedComb :=
  propLogic14 _ _ Shared03.fact735 («conditional_rule.one-point-compactification-t1» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : T1Space (sp30) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact799 fact821
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(T2Space TopologyByExample.OpcHewittCondensedComb) :=
  propLogic19 _ _ _ Shared03.fact745 («conditional_rule.one-point-compactification-t2» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : ¬(T2Space (sp30)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared03.fact738 fact823 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(T25Space (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact484
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(RegularSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(CompletelyRegularSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact808
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(NormalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact809
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(CompletelyNormalSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact810
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact492
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : PreconnectedSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact820 Shared03.fact730
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(TopologyByExample.PathPreconnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(LocallyConnectedSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared03.fact739
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition838 : Nontrivial TopologyByExample.OpcHewittCondensedComb := by
  have h1770 : Nontrivial TopologyByExample.OpcHewittCondensedComb :=
    TopologyByExample.OpcHewittCondensedComb.nontrivial
  exact h1770

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  have _h1771 : Nontrivial TopologyByExample.OpcHewittCondensedComb := condition838
  propLogic69 _ _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact820 Shared03.fact730
    Shared01.fact486 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic1 _ _ fact839 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : TopologyByExample.StronglyConnectedSpace (sp30) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact494 Shared03.fact729
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpcHewittCondensedComb) :=
  propLogic32 _ _ Shared01.fact266
    («conditional_rule.one-point-compactification-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared03.fact738 fact842
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact496
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact497
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact498
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact836
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(DiscreteTopology (sp30)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared02.fact823
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact472
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact473
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact481 Shared03.fact733
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(CompactSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact471
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(ParacompactSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact738 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailNovakIndiscrete) :=
  propLogic1 _ _ fact143 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : PreconnectedSpace TopologyByExample.OmegaOneTailNovak :=
  propLogic3 _ _ fact451 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailNovak) :=
  propLogic1 _ _ fact458 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailNovak)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete :=
  propLogic3 _ _ fact517 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : PreconnectedSpace TopologyByExample.OmegaOneTailRationalsIndiscrete :=
  propLogic3 _ _ fact857 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailRationalsIndiscrete) :=
  propLogic1 _ _ fact519 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : T0Space TopologyByExample.OmegaOneTailRationals :=
    TopologyByExample.OmegaOneTailRationals.t0Space

private theorem fact861 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailRationals :=
    TopologyByExample.OmegaOneTailRationals.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(CompactSpace TopologyByExample.OmegaOneTailRationals) :=
    TopologyByExample.OmegaOneTailRationals.not_compactSpace

private theorem fact863 : ¬(TopologyByExample.HasClosedPoint
    TopologyByExample.OmegaOneTailRationals) :=
  propLogic7 _ _ _ fact861 fact862 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

private theorem condition864 : Nonempty TopologyByExample.OmegaOneTailRationals := by
  have h1816 : Nonempty TopologyByExample.OmegaOneTailRationals :=
    TopologyByExample.OmegaOneTailRationals.nonempty
  exact h1816

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : ¬(T1Space TopologyByExample.OmegaOneTailRationals) :=
  have _h1817 : Nonempty TopologyByExample.OmegaOneTailRationals := condition864
  propLogic1 _ _ fact863 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailRationals :=
  propLogic3 _ _ fact861 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailRationals) :=
    TopologyByExample.OmegaOneTailRationals.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(T2Space TopologyByExample.OmegaOneTailRationals) :=
  propLogic10 _ _ _ fact866 fact867 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(T25Space TopologyByExample.OmegaOneTailRationals) :=
  propLogic1 _ _ fact868 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailRationals :=
  propLogic3 _ _ fact861 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailRationals) :=
    TopologyByExample.OmegaOneTailRationals.not_biconnectedSpace

private theorem fact872 : ¬(Subsingleton TopologyByExample.OmegaOneTailRationals) :=
  propLogic1 _ _ fact871 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailRationals) :=
  propLogic12 _ _ _ fact870 fact872 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

private theorem fact874 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailRationals) :=
  propLogic1 _ _ fact862 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

private theorem fact875 : ¬(R0Space TopologyByExample.OmegaOneTailRationals) :=
  propLogic7 _ _ _ fact861 fact874 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(RegularSpace TopologyByExample.OmegaOneTailRationals) :=
  propLogic1 _ _ fact875 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailRationals) :=
  propLogic2 _ _ _ fact870 fact874 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : CompletelyNormalSpace TopologyByExample.OmegaOneTailRationals :=
    TopologyByExample.OmegaOneTailRationals.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : NormalSpace TopologyByExample.OmegaOneTailRationals :=
  propLogic4 _ _ fact878 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailRationals) :=
  propLogic0 _ _ fact875 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : PreconnectedSpace TopologyByExample.OmegaOneTailRationals :=
  propLogic3 _ _ fact866 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(LocallyConnectedSpace TopologyByExample.OmegaOneTailRationals) :=
    TopologyByExample.OmegaOneTailRationals.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : ¬(LocallyPathConnectedSpace TopologyByExample.OmegaOneTailRationals) :=
  propLogic1 _ _ fact882 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailRationals) :=
  propLogic7 _ _ _ fact861 fact867 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailRationals) :=
  propLogic1 _ _ fact871 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailRationals) :=
  propLogic48 _ _ _ fact866 fact872 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : ¬(TotallyDisconnectedSpace TopologyByExample.OmegaOneTailRationals) :=
  propLogic1 _ _ fact865 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailRationals) :=
  propLogic1 _ _ fact868 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailRationals) :=
  propLogic1 _ _ fact877 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailRationals) :=
    TopologyByExample.OmegaOneTailRationals.not_scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailRationals) :=
  propLogic0 _ _ fact882 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

private theorem fact892 : CountablyCompactSpace TopologyByExample.OmegaOneTailRationals :=
    TopologyByExample.OmegaOneTailRationals.countablyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailRationals) :=
  propLogic10 _ _ _ fact892 fact862 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailRationals) :=
  propLogic0 _ _ fact893 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailRationals) :=
  propLogic0 _ _ fact894 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

private theorem fact896 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailRationals :=
  propLogic4 _ _ fact892 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailRationals :=
  propLogic3 _ _ fact896 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition898 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h1874 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h1874
  have h1873 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h1874
    exact (inferInstance))
  exact h1873

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(T0Space (sp59)) :=
  have _h1872 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1875 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(T1Space (sp59)) :=
  have _h1878 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1879 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(T2Space (sp59)) :=
  have _h1882 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1883 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(T25Space (sp59)) :=
  have _h1886 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1887 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  have _h1890 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1891 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : ¬(RegularSpace (sp59)) :=
  have _h1894 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1895 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic100 _ _ _ fact464 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : ¬(CompletelyRegularSpace (sp59)) :=
  have _h1898 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1899 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic100 _ _ _ fact466 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : NormalSpace (sp59) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ fact468 fact503 Shared00.fact428 Shared02.fact1149
    Shared00.fact454 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : ¬(CompletelyNormalSpace (sp59)) :=
  have _h1904 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic28 _ _ fact470 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : ¬(PerfectlyNormalSpace (sp59)) :=
  have _h1907 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic28 _ _ fact472 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : PreconnectedSpace (sp59) :=
  propLogic5 _ _ _ fact855 Shared00.fact439 (fun _ _ ↦ «conditional_rule.product-connected.forward»
    (X := (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : TopologyByExample.PathPreconnectedSpace (sp59) :=
  propLogic5 _ _ _ fact451 Shared00.fact452 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.OmegaOneTailNovak))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : TopologyByExample.ArcConnectedSpace (sp59) :=
  propLogic130 _ _ _ _ fact445 Shared02.fact871 Shared02.fact878
    («conditional_rule.product-ultraconnected-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : ¬(LocallyConnectedSpace (sp59)) :=
  have _h1916 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1917 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic100 _ _ _ fact477 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : ¬(LocallyPathConnectedSpace (sp59)) :=
  have _h1920 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1921 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic100 _ _ _ fact479 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact913 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic167 _ _ _ fact459 Shared02.fact876
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact915 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : TopologyByExample.StronglyConnectedSpace (sp59) :=
  propLogic5 _ _ _ fact457 Shared02.fact1139 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  have _h1932 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1933 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(TotallyDisconnectedSpace (sp59)) :=
  have _h1936 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1937 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : ¬(TotallySeparatedSpace (sp59)) :=
  have _h1940 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1941 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(ZeroDimensionalSpace (sp59)) :=
  have _h1944 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1945 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic100 _ _ _ fact492 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  have _h1948 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1949 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(DiscreteTopology (sp59)) :=
  have _h1952 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic28 _ _ fact496 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  have _h1955 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1956 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  have _h1959 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1960 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic97 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic172 _ _ _ _ _ fact504 Shared00.fact428
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : ¬(CompactSpace (sp59)) :=
  have _h1965 : Nonempty TopologyByExample.OmegaOneTailNovak := condition448
  have _h1966 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic100 _ _ _ fact446 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : ¬(ParacompactSpace (sp59)) :=
  have _h1969 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic28 _ _ fact507 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailNovak)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic1 _ _ Shared01.fact606 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition931 : Nonempty TopologyByExample.OverlappingInterval := by
  have h1975 : Nonempty TopologyByExample.OverlappingInterval := inferInstance
  exact h1975

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(T0Space (sp38)) :=
  have _h1974 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h1976 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ Shared01.fact622 («conditional_rule.product-t0» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(T1Space (sp38)) :=
  have _h1979 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h1980 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ Shared01.fact624 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(T2Space (sp38)) :=
  have _h1983 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h1984 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ fact634 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(T25Space (sp38)) :=
  have _h1987 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h1988 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ fact636 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  have _h1991 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h1992 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ fact640 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(RegularSpace (sp38)) :=
  have _h1995 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h1996 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ Shared01.fact609 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : ¬(CompletelyRegularSpace (sp38)) :=
  have _h1999 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h2000 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ Shared01.fact610 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(NormalSpace (sp38)) :=
  have _h2003 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  propLogic28 _ _ Shared01.fact761 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : ¬(CompletelyNormalSpace (sp38)) :=
  have _h2006 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic28 _ _ Shared01.fact608 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : ¬(PerfectlyNormalSpace (sp38)) :=
  have _h2009 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic28 _ _ Shared01.fact621 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : PreconnectedSpace (sp38) :=
  propLogic5 _ _ _ Shared01.fact613 Shared01.fact747 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : TopologyByExample.PathPreconnectedSpace (sp38) :=
  propLogic5 _ _ _ Shared01.fact612 Shared01.fact746 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : TopologyByExample.ArcConnectedSpace (sp38) :=
  propLogic130 _ _ _ _ Shared01.fact611 Shared01.fact729 Shared01.fact767
    («conditional_rule.product-ultraconnected-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : LocallyConnectedSpace (sp38) :=
  propLogic5 _ _ _ Shared01.fact617 Shared01.fact759 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(LocallyPathConnectedSpace (sp38)) :=
  have _h2020 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h2021 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ Shared01.fact618 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact946 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic167 _ _ _ fact639 Shared01.fact753
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact948 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : TopologyByExample.StronglyConnectedSpace (sp38) :=
  propLogic5 _ _ _ fact638 Shared01.fact752 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp38)) :=
  have _h2032 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h2033 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ fact658 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : ¬(TotallyDisconnectedSpace (sp38)) :=
  have _h2036 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h2037 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ Shared01.fact625 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(TotallySeparatedSpace (sp38)) :=
  have _h2040 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h2041 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ fact661 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(ZeroDimensionalSpace (sp38)) :=
  have _h2044 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h2045 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ fact663 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  have _h2048 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h2049 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ Shared01.fact623 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ¬(DiscreteTopology (sp38)) :=
  have _h2052 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic28 _ _ fact667 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  have _h2055 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h2056 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ fact666 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  have _h2059 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h2060 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ fact670 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic172 _ _ _ _ _ Shared01.fact616 Shared01.fact736
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(CompactSpace (sp38)) :=
  have _h2065 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition647
  have _h2066 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic100 _ _ _ Shared01.fact607 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(ParacompactSpace (sp38)) :=
  have _h2069 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic28 _ _ Shared01.fact620 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : T0Space TopologyByExample.OmegaOneTailLongCircle :=
    TopologyByExample.OmegaOneTailLongCircle.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : T0Space (sp43) :=
  propLogic5 _ _ _ fact962 Shared03.fact1029 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact964 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailLongCircle :=
    TopologyByExample.OmegaOneTailLongCircle.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(CompactSpace TopologyByExample.OmegaOneTailLongCircle) :=
    TopologyByExample.OmegaOneTailLongCircle.not_compactSpace

private theorem fact966 : ¬(TopologyByExample.HasClosedPoint
    TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic7 _ _ _ fact964 fact965 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

private theorem condition967 : Nonempty TopologyByExample.OmegaOneTailLongCircle := by
  have h2077 : Nonempty TopologyByExample.OmegaOneTailLongCircle :=
    TopologyByExample.OmegaOneTailLongCircle.nonempty
  exact h2077

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : ¬(T1Space TopologyByExample.OmegaOneTailLongCircle) :=
  have _h2078 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  propLogic1 _ _ fact966 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition969 : Nonempty TopologyByExample.PosetTwoZeros := by
  have h2081 : Nonempty TopologyByExample.PosetTwoZeros := inferInstance
  exact h2081

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(T1Space (sp43)) :=
  have _h2080 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2082 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact968 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : ¬(T2Space TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic1 _ _ fact968 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : ¬(T2Space (sp43)) :=
  have _h2087 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2088 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact971 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(T25Space TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic1 _ _ fact971 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : ¬(T25Space (sp43)) :=
  have _h2093 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2094 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact973 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailLongCircle :=
  propLogic3 _ _ fact964 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailLongCircle) :=
    TopologyByExample.OmegaOneTailLongCircle.not_biconnectedSpace

private theorem fact977 : ¬(Subsingleton TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic1 _ _ fact976 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic12 _ _ _ fact975 fact977 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  have _h2103 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2104 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact978 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact980 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic1 _ _ fact965 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

private theorem fact981 : ¬(R0Space TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic7 _ _ _ fact964 fact980 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(RegularSpace TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic1 _ _ fact981 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(RegularSpace (sp43)) :=
  have _h2113 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2114 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact982 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic2 _ _ _ fact975 fact980 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(CompletelyRegularSpace (sp43)) :=
  have _h2119 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2120 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact984 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact986 : TopologyByExample.UltraconnectedSpace (sp43) :=
  propLogic5 _ _ _ fact964 Shared03.fact1039 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : NormalSpace (sp43) :=
  propLogic3 _ _ fact986 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : ¬(CompletelyNormalSpace (sp43)) :=
  have _h2127 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  propLogic28 _ _ Shared03.fact1012 («conditional_rule.product-completely-normal-second-factor» (X
    := (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic0 _ _ fact981 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(PerfectlyNormalSpace (sp43)) :=
  have _h2132 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic28 _ _ fact989 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailLongCircle :=
  propLogic3 _ _ fact964 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : PreconnectedSpace TopologyByExample.OmegaOneTailLongCircle :=
  propLogic3 _ _ fact991 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : PreconnectedSpace (sp43) :=
  propLogic5 _ _ _ fact992 Shared03.fact1022 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.OmegaOneTailLongCircle))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : TopologyByExample.PathPreconnectedSpace (sp43) :=
  propLogic5 _ _ _ fact991 Shared03.fact1040 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailLongCircle :=
    TopologyByExample.OmegaOneTailLongCircle.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic48 _ _ _ fact991 fact977 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : TopologyByExample.ArcConnectedSpace (sp43) :=
  propLogic130 _ _ _ _ Shared03.fact1039 fact995 fact996
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : LocallyConnectedSpace TopologyByExample.OmegaOneTailLongCircle :=
    TopologyByExample.OmegaOneTailLongCircle.locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : LocallyConnectedSpace (sp43) :=
  propLogic5 _ _ _ fact998 Shared03.fact1035 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(LocallyPathConnectedSpace TopologyByExample.OmegaOneTailLongCircle)
    := TopologyByExample.OmegaOneTailLongCircle.not_locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : ¬(LocallyPathConnectedSpace (sp43)) :=
  have _h2149 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2150 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact1000 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic0 _ _ fact1001 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic167 _ _ _ fact977 Shared03.fact1008
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic1 _ _ fact1003 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : TopologyByExample.StronglyConnectedSpace (sp43) :=
  propLogic5 _ _ _ fact975 Shared03.fact1021 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  have _h2161 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2162 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact996 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(TotallyDisconnectedSpace TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic1 _ _ fact968 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(TotallyDisconnectedSpace (sp43)) :=
  have _h2167 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2168 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact1007 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic1 _ _ fact978 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(TotallySeparatedSpace (sp43)) :=
  have _h2173 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2174 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact1009 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic9 _ _ _ fact998 fact1000 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(ZeroDimensionalSpace (sp43)) :=
  have _h2179 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2180 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact1011 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : CompletelyNormalSpace TopologyByExample.OmegaOneTailLongCircle :=
    TopologyByExample.OmegaOneTailLongCircle.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic249 _ _ _ _ fact1013 fact998 fact1000 (fun _ _ _ ↦
    «conditional_rule.completely-normal-locally-connected-scattered-implies-locally-path-connected»
    (X := (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  have _h2185 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2186 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact1014 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic0 _ _ fact1011 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(DiscreteTopology (sp43)) :=
  have _h2191 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic28 _ _ fact1016 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact1018 : CountablyCompactSpace TopologyByExample.OmegaOneTailLongCircle :=
    TopologyByExample.OmegaOneTailLongCircle.countablyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic10 _ _ _ fact1018 fact965 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic0 _ _ fact1019 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  have _h2198 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2199 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact1020 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic8 _ _ _ fact998 fact1000 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  have _h2204 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2205 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact1022 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact1024 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailLongCircle :=
  propLogic4 _ _ fact1018 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailLongCircle :=
  propLogic3 _ _ fact1024 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic172 _ _ _ _ _ fact1025 Shared03.fact1011
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(CompactSpace (sp43)) :=
  have _h2214 : Nonempty TopologyByExample.OmegaOneTailLongCircle := condition967
  have _h2215 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ fact965 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(ParacompactSpace (sp43)) :=
  have _h2218 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic28 _ _ fact1019 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : NormalSpace TopologyByExample.OmegaOneTailLongCircle :=
  propLogic4 _ _ fact1013 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic0 _ _ fact1000 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailLongCircle) :=
  propLogic1 _ _ fact976 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailLongCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar :=
  propLogic3 _ _ fact726 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : PreconnectedSpace TopologyByExample.OmegaOneTailOpenNatHewittStar :=
  propLogic3 _ _ fact1032 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailOpenNatHewittStar) :=
  propLogic1 _ _ fact739 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : T0Space TopologyByExample.OmegaOneTailSierpinskiCircle :=
    TopologyByExample.OmegaOneTailSierpinskiCircle.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle :=
    TopologyByExample.OmegaOneTailSierpinskiCircle.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(CompactSpace TopologyByExample.OmegaOneTailSierpinskiCircle) :=
    TopologyByExample.OmegaOneTailSierpinskiCircle.not_compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(TopologyByExample.HasClosedPoint
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic7 _ _ _ fact1036 fact1037 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

private theorem condition1039 : Nonempty TopologyByExample.OmegaOneTailSierpinskiCircle := by
  have h2235 : Nonempty TopologyByExample.OmegaOneTailSierpinskiCircle :=
    TopologyByExample.OmegaOneTailSierpinskiCircle.nonempty
  exact h2235

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(T1Space TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  have _h2236 : Nonempty TopologyByExample.OmegaOneTailSierpinskiCircle := condition1039
  propLogic1 _ _ fact1038 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle :=
    TopologyByExample.OmegaOneTailSierpinskiCircle.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
    TopologyByExample.OmegaOneTailSierpinskiCircle.not_locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(T2Space TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic10 _ _ _ fact1041 fact1042 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(T25Space TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic1 _ _ fact1043 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle :=
  propLogic3 _ _ fact1036 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
    TopologyByExample.OmegaOneTailSierpinskiCircle.not_biconnectedSpace

private theorem fact1047 : ¬(Subsingleton TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic1 _ _ fact1046 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic12 _ _ _ fact1045 fact1047 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(RegularSpace TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic12 _ _ _ fact1035 fact1044 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.OmegaOneTailSierpinskiCircle)))

private theorem fact1050 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic1 _ _ fact1037 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic2 _ _ _ fact1045 fact1050 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : CompletelyNormalSpace TopologyByExample.OmegaOneTailSierpinskiCircle :=
    TopologyByExample.OmegaOneTailSierpinskiCircle.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : NormalSpace TopologyByExample.OmegaOneTailSierpinskiCircle :=
  propLogic4 _ _ fact1052 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

private theorem fact1054 : ¬(R0Space TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic7 _ _ _ fact1036 fact1050 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic0 _ _ fact1054 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle :=
  propLogic3 _ _ fact1036 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : PreconnectedSpace TopologyByExample.OmegaOneTailSierpinskiCircle :=
  propLogic3 _ _ fact1056 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle :=
    TopologyByExample.OmegaOneTailSierpinskiCircle.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : LocallyConnectedSpace TopologyByExample.OmegaOneTailSierpinskiCircle :=
  propLogic3 _ _ fact1041 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic1 _ _ fact1046 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic0 _ _ fact1042 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic10 _ _ _ fact1041 fact1061 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic27 _ _ _ fact1059 fact1061 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailSierpinskiCircle)
    :=
  propLogic1 _ _ fact1043 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

private theorem fact1065 : CountablyCompactSpace TopologyByExample.OmegaOneTailSierpinskiCircle :=
    TopologyByExample.OmegaOneTailSierpinskiCircle.countablyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic10 _ _ _ fact1065 fact1037 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic9 _ _ _ fact1059 fact1066 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-paracompact» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic11 _ _ _ fact1058 fact1047 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic0 _ _ fact1043 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) :=
  propLogic0 _ _ fact1069 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle :=
  propLogic4 _ _ fact1065 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle :=
  propLogic3 _ _ fact1071 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailSierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : T0Space (sp40) :=
  propLogic178 _ _ Shared02.fact702 Shared02.fact702 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : ¬(T1Space (sp40)) :=
  propLogic179 _ _ Shared02.fact704 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(T2Space (sp40)) :=
  propLogic179 _ _ Shared02.fact705 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(T25Space (sp40)) :=
  propLogic179 _ _ Shared02.fact709 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact695 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(RegularSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact700 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard11
