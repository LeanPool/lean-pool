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
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.CircleTwoOrigins
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SierpinskiCircle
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
import LeanPool.TopologyByExample.Theorems.DoubledCircleArcs
import LeanPool.TopologyByExample.Theorems.Dowker
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.FilterAttachment
import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupBoost
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
import LeanPool.TopologyByExample.Theorems.IndependentLinkedMatrix
import LeanPool.TopologyByExample.Theorems.Indiscrete
public import LeanPool.TopologyByExample.Theorems.IndiscreteCardinality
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

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard01

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := (TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.CircleTwoOrigins)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.KnasterKuratowskiFan)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (OnePoint TopologyByExample.LongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := (TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := (OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := (TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := (WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := (TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := (ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (ℕ → Bool) ⊕ (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (unitInterval) × (OnePoint TopologyByExample.LongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := (ℕ → Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := TopologyByExample.ClosedExtension (ℕ → Bool)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (OnePoint TopologyByExample.LongRay) × (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := (ℕ → Bool) × (TopologyByExample.OmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := (ℚ) ⊕ (TopologyByExample.BingHArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := (TopologyByExample.Butterfly) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (ℕ → Bool) ⊕ (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := OnePoint TopologyByExample.LongRay

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T0Space (sp33) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact162 Shared01.fact931
    («conditional_rule.wedge-t0» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : T1Space (sp33) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact167 Shared01.fact920
    («conditional_rule.wedge-t1» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : T2Space (sp33) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact176 Shared01.fact919
    («conditional_rule.wedge-t2» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : T25Space (sp33) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact192 Shared01.fact918
    («conditional_rule.wedge-urysohn» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : TopologyByExample.FunctionallyHausdorffSpace (sp33) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact163 Shared01.fact917
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(RegularSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared01.fact905
    («conditional_rule.wedge-regular» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared01.fact911
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(NormalSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared01.fact909
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(CompletelyNormalSpace (sp33)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared01.fact910
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact10 : PreconnectedSpace (sp33) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared03.fact351 Shared01.fact912
    («conditional_rule.wedge-connected» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact11 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : LocallyConnectedSpace (sp33) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact178 Shared01.fact926
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition16 : Nontrivial (sp71) := by
  have h34 : Nontrivial (sp71) := inferInstance
  exact h34

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  have _h35 : Nontrivial (sp71) := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared03.fact351 Shared01.fact912
    Shared01.fact923 («conditional_rule.wedge-not-biconnected-right» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic1 _ _ fact17 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(DiscreteTopology (sp33)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologyByExample.CountablyMetacompactSpace (sp33)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(CompactSpace (sp33)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared01.fact903
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(ParacompactSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact922 Shared01.fact927
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.RudinArcSpace))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : T1Space TopologyByExample.CircleTwoOrigins :=
    TopologyByExample.CircleTwoOrigins.t1Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : T0Space TopologyByExample.CircleTwoOrigins :=
  propLogic3 _ _ fact34 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) :=
  propLogic14 _ _ fact35 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)) :=
  propLogic113 _ _ _ _ _ fact33 Shared02.fact384 fact36 Shared01.fact657
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact990 fact37
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : T0Space (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact861 fact38
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(T1Space (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact862 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(T2Space (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact863 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(T25Space (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact867 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic111 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact849
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(RegularSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact859 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic111 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact844
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.CircleTwoOrigins)))

private theorem fact47 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)) :=
  propLogic113 _ _ _ _ _ fact33 Shared02.fact384 fact46 Shared00.fact260
    («conditional_rule.wedge-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins))) (Y := (TopologyByExample.ContinuumCube)))

private theorem fact48 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact387 fact47
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : NormalSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact855 fact48
    («conditional_rule.wedge-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic111 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact843
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact858
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

private theorem fact52 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

private theorem fact53 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)) :=
  propLogic109 _ _ _ _ _ fact33 Shared02.fact384 fact52 Shared00.fact245
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins))) (Y := (TopologyByExample.ContinuumCube)))

private theorem fact54 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))) :=
  propLogic185 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact370 fact53
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : PreconnectedSpace (sp0) :=
  propLogic109 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact845 fact54
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

private theorem fact56 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

private theorem fact57 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)) :=
  propLogic113 _ _ _ _ _ fact33 Shared02.fact384 fact56 Shared00.fact244
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins))) (Y := (TopologyByExample.ContinuumCube)))

private theorem fact58 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact372 fact57
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact857 fact58
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : TopologyByExample.ArcConnectedSpace TopologyByExample.CircleTwoOrigins :=
    TopologyByExample.WithOrigins.arcConnectedSpace_circle

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CircleTwoOrigins := TopologyByExample.WithOrigins.locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : LocallyPathConnectedSpace TopologyByExample.CircleTwoOrigins :=
  propLogic4 _ _ fact61 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

private theorem fact63 : LocallyCompactSpace TopologyByExample.CircleTwoOrigins :=
    TopologyByExample.DomainTheorySeedValues.circleTwoOrigins_locallyCompactSpace

private theorem fact64 : ¬(PrespectralSpace TopologyByExample.CircleTwoOrigins) :=
    TopologyByExample.DomainTheorySeedValues.circleTwoOrigins_not_prespectralSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(ZeroDimensionalSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic10 _ _ _ fact63 fact64 (fun _ _ ↦
    «conditional_rule.zero-dimensional-locally-compact-implies-compact-open-basis» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : ¬(DiscreteTopology TopologyByExample.CircleTwoOrigins) :=
  propLogic0 _ _ fact65 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CircleTwoOrigins) :=
  propLogic10 _ _ _ fact62 fact66 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) :=
  propLogic91 _ _ _ fact60 fact67 («conditional_rule.open-extension-nonconstant-path-arc-connected»
    (X := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)) :=
  propLogic109 _ _ _ _ _ fact33 Shared02.fact384 fact68 Shared02.fact385
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))) :=
  propLogic185 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact373 fact69
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : TopologyByExample.ArcConnectedSpace (sp0) :=
  propLogic109 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact840 fact70
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : LocallyConnectedSpace TopologyByExample.CircleTwoOrigins :=
  propLogic3 _ _ fact62 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) :=
  propLogic14 _ _ fact72 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)) :=
  propLogic113 _ _ _ _ _ fact33 Shared02.fact384 fact73 Shared02.fact392
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact402 fact74
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : LocallyConnectedSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact852 fact75
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

private theorem fact77 : LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) :=
  propLogic14 _ _ fact62 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)) :=
  propLogic113 _ _ _ _ _ fact33 Shared02.fact384 fact77 Shared02.fact391
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins))) (Y := (TopologyByExample.ContinuumCube)))

private theorem fact79 : LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact371 fact78
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : LocallyPathConnectedSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact853 fact79
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact851
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

private theorem fact82 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact997
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact850 fact31 fact82
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  propLogic8 _ _ _ fact59 fact83 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic8 _ _ _ fact76 fact83 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact865
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact864
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact866
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact868
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact860
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(DiscreteTopology (sp0)) :=
  propLogic111 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact848
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact854
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic111 _ _ _ _ _ Shared03.fact850 fact31 Shared03.fact842
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

private theorem fact94 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared03.fact850 fact31 fact94
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))

private theorem fact96 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact379 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(CompactSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared03.fact850 fact31 fact96 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact32 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(ParacompactSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact850 fact31 fact98 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : T2Space TopologyByExample.BridgeProfiles.CorkscrewBalogh :=
    TopologyByExample.BridgeProfiles.CorkscrewBalogh.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : T1Space TopologyByExample.BridgeProfiles.CorkscrewBalogh :=
  propLogic3 _ _ fact100 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : T0Space TopologyByExample.BridgeProfiles.CorkscrewBalogh :=
  propLogic3 _ _ fact101 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : RegularSpace TopologyByExample.BridgeProfiles.CorkscrewBalogh :=
    TopologyByExample.BridgeProfiles.CorkscrewBalogh.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : T25Space TopologyByExample.BridgeProfiles.CorkscrewBalogh :=
  propLogic36 _ _ _ fact102 fact103 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
    TopologyByExample.BridgeProfiles.CorkscrewBalogh.not_functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic38 _ _ _ fact102 fact105 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : R0Space TopologyByExample.BridgeProfiles.CorkscrewBalogh :=
  propLogic3 _ _ fact103 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : ¬(NormalSpace TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic39 _ _ _ fact107 fact106 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic0 _ _ fact108 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
    TopologyByExample.BridgeProfiles.CorkscrewBalogh.not_countablyMetacompactSpace

private theorem fact111 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic1 _ _ fact110 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(PerfectlyNormalSpace TopologyByExample.BridgeProfiles.CorkscrewBalogh)
    :=
  propLogic1 _ _ fact111 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh :=
    TopologyByExample.BridgeProfiles.CorkscrewBalogh.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : PreconnectedSpace TopologyByExample.BridgeProfiles.CorkscrewBalogh :=
  propLogic4 _ _ fact113 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
    TopologyByExample.BridgeProfiles.CorkscrewBalogh.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic11 _ _ _ fact113 fact115 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic0 _ _ fact116 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic11 _ _ _ fact113 fact115 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic1 _ _ fact118 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic0 _ _ fact119 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
    TopologyByExample.BridgeProfiles.CorkscrewBalogh.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh :=
  propLogic41 _ _ _ fact113 fact100 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

private theorem condition123 : Nonempty TopologyByExample.BridgeProfiles.CorkscrewBalogh := by
  have h225 : Nonempty TopologyByExample.BridgeProfiles.CorkscrewBalogh := inferInstance
  exact h225

private theorem fact124 : ¬(Subsingleton TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  have _h226 : Nonempty TopologyByExample.BridgeProfiles.CorkscrewBalogh := condition123
  propLogic1 _ _ fact121 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic9 _ _ _ fact114 fact124 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : ¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic1 _ _ fact105 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.CorkscrewBalogh)
    :=
  propLogic48 _ _ _ fact102 fact126 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic11 _ _ _ fact113 fact115 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic0 _ _ fact118 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic1 _ _ fact105 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic0 _ _ fact130 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic0 _ _ fact131 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(CompactSpace TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic188 _ _ _ _ fact100 fact113 fact124 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(ParacompactSpace TopologyByExample.BridgeProfiles.CorkscrewBalogh) :=
  propLogic1 _ _ fact111 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.BridgeProfiles.CorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : T2Space TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : T1Space TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
  propLogic3 _ _ fact135 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : T0Space TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
  propLogic3 _ _ fact136 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh.functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : T25Space TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
  propLogic4 _ _ fact138 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : RegularSpace TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh.not_completelyRegularSpace

private theorem fact142 : R0Space TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
  propLogic3 _ _ fact140 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(NormalSpace TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic39 _ _ _ fact142 fact141 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic0 _ _ fact143 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh.not_countablyMetacompactSpace

private theorem fact146 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic1 _ _ fact145 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic1 _ _ fact146 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : PreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
  propLogic4 _ _ fact148 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
  propLogic41 _ _ _ fact148 fact135 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh.not_hasDispersionPoint

private theorem condition152 : Nonempty TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh :=
    by
  have h269 : Nonempty TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh := inferInstance
  exact h269

private theorem fact153 : ¬(Subsingleton TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  have _h270 : Nonempty TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh := condition152
  propLogic1 _ _ fact151 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic2 _ _ _ fact150 fact153 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic12 _ _ _ fact148 fact153 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic54 _ _ _ _ fact148 fact135 fact153 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic1 _ _ fact156 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic27 _ _ _ fact140 fact141 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(DiscreteTopology
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic0 _ _ fact158 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic9 _ _ _ fact148 fact159 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic66 _ _ _ fact138 fact153 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic9 _ _ _ fact149 fact153 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic1 _ _ fact162 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic1 _ _ fact141 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic8 _ _ _ fact136 fact162 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic0 _ _ fact147 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic0 _ _ fact166 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : ¬(CompactSpace TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic0 _ _ fact158 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : ¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) :=
  propLogic1 _ _ fact146 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : T2Space TopologyByExample.BridgeProfiles.DeletedPlankBalogh :=
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : T1Space TopologyByExample.BridgeProfiles.DeletedPlankBalogh :=
  propLogic3 _ _ fact170 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : T0Space TopologyByExample.BridgeProfiles.DeletedPlankBalogh :=
  propLogic3 _ _ fact171 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh :=
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh.completelyRegularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : RegularSpace TopologyByExample.BridgeProfiles.DeletedPlankBalogh :=
  propLogic4 _ _ fact173 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : T25Space TopologyByExample.BridgeProfiles.DeletedPlankBalogh :=
  propLogic36 _ _ _ fact172 fact174 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh :=
  propLogic6 _ _ _ fact173 fact172 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(NormalSpace TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh.not_normalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic0 _ _ fact177 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic1 _ _ fact178 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh :=
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : PreconnectedSpace TopologyByExample.BridgeProfiles.DeletedPlankBalogh :=
  propLogic4 _ _ fact180 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh :=
  propLogic41 _ _ _ fact180 fact170 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh.not_hasDispersionPoint

private theorem condition184 : Nonempty TopologyByExample.BridgeProfiles.DeletedPlankBalogh := by
  have h323 : Nonempty TopologyByExample.BridgeProfiles.DeletedPlankBalogh := inferInstance
  exact h323

private theorem fact185 : ¬(Subsingleton TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  have _h324 : Nonempty TopologyByExample.BridgeProfiles.DeletedPlankBalogh := condition184
  propLogic1 _ _ fact183 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic2 _ _ _ fact182 fact185 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic12 _ _ _ fact180 fact185 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic54 _ _ _ _ fact180 fact170 fact185 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic1 _ _ fact188 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

private theorem fact190 : ¬(TopologyByExample.FullyT4Space
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic0 _ _ fact177 (fun _ ↦ «conditional_rule.fully-t4-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic0 _ _ fact190 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic9 _ _ _ fact180 fact191 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(CompactSpace TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic38 _ _ _ fact170 fact177 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

private theorem fact194 : ¬(IndiscreteTopology
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic1 _ _ fact193 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic48 _ _ _ fact173 fact194 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic9 _ _ _ fact181 fact185 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : ¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic1 _ _ fact196 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : ¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic9 _ _ _ fact181 fact194 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic8 _ _ _ fact171 fact196 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : ¬(ParacompactSpace TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic39 _ _ _ fact170 fact177 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic0 _ _ fact200 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
  propLogic0 _ _ fact201 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) :=
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh :=
    TopologyByExample.BridgeProfiles.PlankBalogh.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(CompletelyNormalSpace TopologyByExample.BridgeProfiles.PlankBalogh) :=
    TopologyByExample.BridgeProfiles.PlankBalogh.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : T0Space TopologyByExample.BridgeProfiles.PlankBalogh :=
  propLogic189 _ _ _ fact204 fact205 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : T2Space TopologyByExample.BridgeProfiles.PlankBalogh :=
    TopologyByExample.BridgeProfiles.PlankBalogh.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : T1Space TopologyByExample.BridgeProfiles.PlankBalogh :=
  propLogic3 _ _ fact207 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : NormalSpace TopologyByExample.BridgeProfiles.PlankBalogh :=
    TopologyByExample.BridgeProfiles.PlankBalogh.normalSpace

private theorem fact210 : R0Space TopologyByExample.BridgeProfiles.PlankBalogh :=
  propLogic3 _ _ fact208 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : CompletelyRegularSpace TopologyByExample.BridgeProfiles.PlankBalogh :=
  propLogic5 _ _ _ fact209 fact210 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.PlankBalogh :=
  propLogic6 _ _ _ fact211 fact206 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : T25Space TopologyByExample.BridgeProfiles.PlankBalogh :=
  propLogic4 _ _ fact212 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : RegularSpace TopologyByExample.BridgeProfiles.PlankBalogh :=
  propLogic4 _ _ fact211 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(PerfectlyNormalSpace TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic1 _ _ fact205 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : PreconnectedSpace TopologyByExample.BridgeProfiles.PlankBalogh :=
  propLogic4 _ _ fact204 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh :=
  propLogic41 _ _ _ fact204 fact207 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
    TopologyByExample.BridgeProfiles.PlankBalogh.not_hasDispersionPoint

private theorem condition219 : Nonempty TopologyByExample.BridgeProfiles.PlankBalogh := by
  have h381 : Nonempty TopologyByExample.BridgeProfiles.PlankBalogh := inferInstance
  exact h381

private theorem fact220 : ¬(Subsingleton TopologyByExample.BridgeProfiles.PlankBalogh) :=
  have _h382 : Nonempty TopologyByExample.BridgeProfiles.PlankBalogh := condition219
  propLogic1 _ _ fact218 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic2 _ _ _ fact217 fact220 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic12 _ _ _ fact204 fact220 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : ¬(LocallyConnectedSpace TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic54 _ _ _ _ fact204 fact207 fact220 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : ¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic1 _ _ fact223 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

private theorem fact225 : ¬(∃ o : LinearOrder TopologyByExample.BridgeProfiles.PlankBalogh,
    @OrderTopology TopologyByExample.BridgeProfiles.PlankBalogh _ o.toPreorder) := by
  have h394 : (∃ o : LinearOrder TopologyByExample.BridgeProfiles.PlankBalogh, @OrderTopology
    TopologyByExample.BridgeProfiles.PlankBalogh _ o.toPreorder) → (CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) := by
    let X : Type _ := TopologyByExample.BridgeProfiles.PlankBalogh
    intro h1
    exact («conditional_rule.linearly-orderable-implies-completely-normal» (X := X) (h1 := h1) :
    CompletelyNormalSpace TopologyByExample.BridgeProfiles.PlankBalogh)
  have h393 : ¬(∃ o : LinearOrder TopologyByExample.BridgeProfiles.PlankBalogh, @OrderTopology
    TopologyByExample.BridgeProfiles.PlankBalogh _ o.toPreorder) := propLogic1
    (CompletelyNormalSpace TopologyByExample.BridgeProfiles.PlankBalogh) (∃ o : LinearOrder
    TopologyByExample.BridgeProfiles.PlankBalogh, @OrderTopology
    TopologyByExample.BridgeProfiles.PlankBalogh _ o.toPreorder) fact205 h394
  exact h393

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic0 _ _ fact225 (fun _ ↦ «conditional_rule.discrete-implies-linearly-orderable» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic9 _ _ _ fact204 fact226 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

private theorem fact228 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic190 _ _ _ _ fact204 fact218 fact205 (fun _ _ h3 ↦
    «conditional_rule.ultraconnected-biconnected-not-dispersion-implies-completely-normal» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic11 _ _ _ fact209 fact228 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : ¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.PlankBalogh)
    :=
  propLogic9 _ _ _ fact216 fact220 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic1 _ _ fact230 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.BridgeProfiles.PlankBalogh)))

private theorem fact232 : ¬(IndiscreteTopology TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic0 _ _ fact215 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic9 _ _ _ fact216 fact232 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic8 _ _ _ fact208 fact230 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic0 _ _ fact215 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic0 _ _ fact235 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
    TopologyByExample.BridgeProfiles.PlankBalogh.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : ¬(CompactSpace TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic188 _ _ _ _ fact207 fact204 fact220 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

private theorem fact239 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic1 _ _ fact237 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(ParacompactSpace TopologyByExample.BridgeProfiles.PlankBalogh) :=
  propLogic1 _ _ fact239 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.BridgeProfiles.PlankBalogh)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : T2Space TopologyByExample.BridgeProfiles.BaloghOnly :=
    TopologyByExample.BridgeProfiles.BaloghOnly.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : T1Space TopologyByExample.BridgeProfiles.BaloghOnly :=
  propLogic3 _ _ fact241 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : T0Space TopologyByExample.BridgeProfiles.BaloghOnly :=
  propLogic3 _ _ fact242 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact244 : CompletelyNormalSpace TopologyByExample.BridgeProfiles.BaloghOnly :=
    TopologyByExample.BridgeProfiles.BaloghOnly.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : NormalSpace TopologyByExample.BridgeProfiles.BaloghOnly :=
  propLogic4 _ _ fact244 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

private theorem fact246 : R0Space TopologyByExample.BridgeProfiles.BaloghOnly :=
  propLogic3 _ _ fact242 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : CompletelyRegularSpace TopologyByExample.BridgeProfiles.BaloghOnly :=
  propLogic5 _ _ _ fact245 fact246 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.BaloghOnly :=
  propLogic6 _ _ _ fact247 fact243 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : T25Space TopologyByExample.BridgeProfiles.BaloghOnly :=
  propLogic4 _ _ fact248 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : RegularSpace TopologyByExample.BridgeProfiles.BaloghOnly :=
  propLogic4 _ _ fact247 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
    TopologyByExample.BridgeProfiles.BaloghOnly.not_countablyMetacompactSpace

private theorem fact252 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic1 _ _ fact251 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : ¬(PerfectlyNormalSpace TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic1 _ _ fact252 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly :=
    TopologyByExample.BridgeProfiles.BaloghOnly.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : PreconnectedSpace TopologyByExample.BridgeProfiles.BaloghOnly :=
  propLogic4 _ _ fact254 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly :=
  propLogic41 _ _ _ fact254 fact241 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
    TopologyByExample.BridgeProfiles.BaloghOnly.not_hasDispersionPoint

private theorem condition258 : Nonempty TopologyByExample.BridgeProfiles.BaloghOnly := by
  have h447 : Nonempty TopologyByExample.BridgeProfiles.BaloghOnly := inferInstance
  exact h447

private theorem fact259 : ¬(Subsingleton TopologyByExample.BridgeProfiles.BaloghOnly) :=
  have _h448 : Nonempty TopologyByExample.BridgeProfiles.BaloghOnly := condition258
  propLogic1 _ _ fact257 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic2 _ _ _ fact256 fact259 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic12 _ _ _ fact254 fact259 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : ¬(LocallyConnectedSpace TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic54 _ _ _ _ fact254 fact241 fact259 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : ¬(LocallyPathConnectedSpace TopologyByExample.BridgeProfiles.BaloghOnly)
    :=
  propLogic1 _ _ fact262 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic66 _ _ _ fact255 fact259 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic9 _ _ _ fact254 fact264 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

private theorem fact266 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic1 _ _ fact260 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic11 _ _ _ fact245 fact266 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic9 _ _ _ fact255 fact259 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic1 _ _ fact268 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic48 _ _ _ fact243 fact269 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic8 _ _ _ fact242 fact268 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic0 _ _ fact253 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic0 _ _ fact272 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(CompactSpace TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic188 _ _ _ _ fact241 fact254 fact259 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.BaloghOnly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(ParacompactSpace TopologyByExample.BridgeProfiles.BaloghOnly) :=
  propLogic1 _ _ fact252 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.BridgeProfiles.BaloghOnly)))

private theorem fact276 : TopologyByExample.HasClosedPoint ((ℕ → Bool) ×
    (TopologyByExample.LongLine)) :=
  propLogic49 _ _ _ Shared00.fact69 Shared03.fact413 (fun _ _ ↦
    «conditional_rule.product-has-closed-point» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(T0Space (sp42)) :=
  propLogic47 _ _ fact276 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(T1Space (sp42)) :=
  propLogic1 _ _ fact277 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(T2Space (sp42)) :=
  propLogic1 _ _ fact278 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(T25Space (sp42)) :=
  propLogic1 _ _ fact279 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  propLogic0 _ _ fact280 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp42)))

private theorem fact282 : RegularSpace ((ℕ → Bool) × (TopologyByExample.LongLine)) :=
  propLogic49 _ _ _ Shared01.fact853 Shared02.fact921 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : RegularSpace (sp42) :=
  propLogic81 _ _ _ fact276 fact282 («conditional_rule.indiscrete-loop-blowup-regular» (X := ((ℕ →
    Bool) × (TopologyByExample.LongLine))))

private theorem fact284 : CompletelyRegularSpace ((ℕ → Bool) × (TopologyByExample.LongLine)) :=
  propLogic49 _ _ _ Shared01.fact839 Shared02.fact922 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : CompletelyRegularSpace (sp42) :=
  propLogic61 _ _ _ fact276 fact284 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := ((ℕ → Bool) × (TopologyByExample.LongLine))))

private theorem fact286 : NormalSpace ((ℕ → Bool) × (TopologyByExample.LongLine)) :=
  propLogic96 _ _ _ _ _ _ _ _ _ _ _ Shared01.fact843 Shared01.fact853 Shared01.fact854
    Shared03.fact469 Shared03.fact448
    («conditional_rule.product-normal-compact-regular-second-countable» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : NormalSpace (sp42) :=
  propLogic81 _ _ _ fact276 fact286 («conditional_rule.indiscrete-loop-blowup-normal» (X := ((ℕ →
    Bool) × (TopologyByExample.LongLine))))

private theorem fact288 : ¬(CompletelyNormalSpace ((ℕ → Bool) × (TopologyByExample.LongLine))) :=
  propLogic94 _ _ _ _ _ _ _ _ _ Shared02.fact905 Shared01.fact829 Shared01.fact833 Shared01.fact835
    («conditional_rule.product-first-countable-not-completely-normal» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic120 _ _ _ fact276 fact288 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := ((ℕ → Bool) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition290 : Nonempty (ℕ → Bool) := by
  have h511 : Nonempty (ℕ → Bool) := inferInstance
  exact h511

private theorem fact291 : ¬(PerfectlyNormalSpace ((ℕ → Bool) × (TopologyByExample.LongLine))) :=
  have _h512 : Nonempty (ℕ → Bool) := condition290
  propLogic28 _ _ Shared02.fact905 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (ℕ → Bool)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic84 _ _ _ fact276 fact291 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := ((ℕ → Bool) × (TopologyByExample.LongLine))))

private theorem condition293 : Nonempty TopologyByExample.LongLine := by
  have h518 : Nonempty TopologyByExample.LongLine := inferInstance
  exact h518

private theorem fact294 : ¬(PreconnectedSpace ((ℕ → Bool) × (TopologyByExample.LongLine))) :=
  have _h517 : Nonempty (ℕ → Bool) := condition290
  have _h519 : Nonempty TopologyByExample.LongLine := condition293
  propLogic68 _ _ _ Shared00.fact49 («conditional_rule.product-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(PreconnectedSpace (sp42)) :=
  propLogic120 _ _ _ fact276 fact294 («conditional_rule.indiscrete-loop-blowup-connected» (X := ((ℕ
    → Bool) × (TopologyByExample.LongLine))))

private theorem fact296 : ¬(TopologyByExample.PathPreconnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.LongLine))) :=
  have _h524 : Nonempty (ℕ → Bool) := condition290
  have _h525 : Nonempty TopologyByExample.LongLine := condition293
  propLogic68 _ _ _ Shared00.fact39 («conditional_rule.product-path-connected» (X := (ℕ → Bool)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(TopologyByExample.PathPreconnectedSpace (sp42)) :=
  propLogic84 _ _ _ fact276 fact296 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    ((ℕ → Bool) × (TopologyByExample.LongLine))))

private theorem fact298 : ¬(TopologyByExample.ArcConnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.LongLine))) :=
  propLogic0 _ _ fact296 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X := ((ℕ
    → Bool) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic120 _ _ _ fact276 fact298 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    ((ℕ → Bool) × (TopologyByExample.LongLine))))

private theorem fact300 : ¬(LocallyConnectedSpace ((ℕ → Bool) × (TopologyByExample.LongLine))) :=
  have _h534 : Nonempty (ℕ → Bool) := condition290
  have _h535 : Nonempty TopologyByExample.LongLine := condition293
  propLogic68 _ _ _ Shared00.fact72 («conditional_rule.product-locally-connected» (X := (ℕ → Bool))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(LocallyConnectedSpace (sp42)) :=
  propLogic84 _ _ _ fact276 fact300 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := ((ℕ → Bool) × (TopologyByExample.LongLine))))

private theorem fact302 : ¬(LocallyPathConnectedSpace ((ℕ → Bool) × (TopologyByExample.LongLine)))
    :=
  have _h540 : Nonempty (ℕ → Bool) := condition290
  have _h541 : Nonempty TopologyByExample.LongLine := condition293
  propLogic68 _ _ _ Shared00.fact70 («conditional_rule.product-locally-path-connected» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic84 _ _ _ fact276 fact302
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic47 _ _ fact276 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := ((ℕ → Bool) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic24 _ _ fact276 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := ((ℕ →
    Bool) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic1 _ _ fact305 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  propLogic47 _ _ fact276 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    ((ℕ → Bool) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic47 _ _ fact276 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := ((ℕ → Bool) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic0 _ _ fact308 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic1 _ _ fact309 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic47 _ _ fact276 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X := ((ℕ
    → Bool) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  propLogic0 _ _ fact277 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(DiscreteTopology (sp42)) :=
  propLogic0 _ _ fact301 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic0 _ _ fact292 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic0 _ _ fact314 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp42)))

private theorem fact316 : TopologyByExample.CountablyMetacompactSpace ((ℕ → Bool) ×
    (TopologyByExample.LongLine)) :=
  propLogic95 _ _ _ _ _ Shared01.fact843 Shared03.fact449
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic61 _ _ _ fact276 fact316
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))

private theorem fact318 : ¬(CompactSpace ((ℕ → Bool) × (TopologyByExample.LongLine))) :=
  have _h574 : Nonempty (ℕ → Bool) := condition290
  have _h575 : Nonempty TopologyByExample.LongLine := condition293
  propLogic93 _ _ _ Shared03.fact414 («conditional_rule.product-compact» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(CompactSpace (sp42)) :=
  propLogic120 _ _ _ fact276 fact318 («conditional_rule.indiscrete-loop-blowup-compact» (X := ((ℕ →
    Bool) × (TopologyByExample.LongLine))))

private theorem fact320 : ¬(ParacompactSpace ((ℕ → Bool) × (TopologyByExample.LongLine))) :=
  have _h580 : Nonempty (ℕ → Bool) := condition290
  propLogic28 _ _ Shared03.fact472 («conditional_rule.product-paracompact-second-factor» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : ¬(ParacompactSpace (sp42)) :=
  propLogic84 _ _ _ fact276 fact320 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    ((ℕ → Bool) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : T0Space (sp68) :=
  propLogic137 _ _ _ Shared03.fact784 Shared02.fact154 («conditional_rule.sum-t0» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : T1Space (sp68) :=
  propLogic137 _ _ _ Shared03.fact760 Shared02.fact153 («conditional_rule.sum-t1» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : T2Space (sp68) :=
  propLogic137 _ _ _ Shared03.fact759 Shared02.fact136 («conditional_rule.sum-t2» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : T25Space (sp68) :=
  propLogic137 _ _ _ Shared03.fact1060 Shared02.fact167 («conditional_rule.sum-urysohn» (X := (ℚ))
    (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : TopologyByExample.FunctionallyHausdorffSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact1057 Shared02.fact155
    («conditional_rule.sum-functionally-hausdorff» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : RegularSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact780 Shared02.fact160 («conditional_rule.sum-regular» (X := (ℚ))
    (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : CompletelyRegularSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact782 Shared02.fact149 («conditional_rule.sum-completely-regular»
    (X := (ℚ)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : NormalSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact779 Shared02.fact147 («conditional_rule.sum-normal» (X := (ℚ)) (Y
    := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact330 : CompletelyNormalSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact1052 Shared02.fact146 («conditional_rule.sum-completely-normal»
    (X := (ℚ)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : PerfectlyNormalSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact1051 Shared02.fact145 («conditional_rule.sum-perfectly-normal» (X
    := (ℚ)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition332 : Nonempty ℚ := by
  have h604 : Nonempty ℚ := inferInstance
  exact h604

private theorem condition333 : Nonempty TopologyByExample.BingHArcSpace := by
  have h606 : Nonempty TopologyByExample.BingHArcSpace := inferInstance
  exact h606

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(PreconnectedSpace (sp68)) :=
  have _h605 : Nonempty ℚ := condition332
  have _h607 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(TopologyByExample.PathPreconnectedSpace (sp68)) :=
  have _h610 : Nonempty ℚ := condition332
  have _h611 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(TopologyByExample.ArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact335 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(LocallyConnectedSpace (sp68)) :=
  propLogic68 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(LocallyPathConnectedSpace (sp68)) :=
  propLogic68 _ _ _ Shared03.fact791 («conditional_rule.sum-locally-path-connected» (X := (ℚ)) (Y
    := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic68 _ _ _ Shared03.fact790 («conditional_rule.sum-locally-arc-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic0 _ _ fact334 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact165 («conditional_rule.sum-totally-path-disconnected» (X := (ℚ))
    (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic12 _ _ _ fact323 fact341 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  have _h628 : Nonempty ℚ := condition332
  have _h629 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(TotallyDisconnectedSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact164 («conditional_rule.sum-totally-disconnected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(TotallySeparatedSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact166 («conditional_rule.sum-totally-separated» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(ZeroDimensionalSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact168 («conditional_rule.sum-zero-dimensional» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact161 («conditional_rule.sum-scattered» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : ¬(DiscreteTopology (sp68)) :=
  propLogic93 _ _ _ Shared02.fact152 («conditional_rule.sum-discrete» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact143 («conditional_rule.sum-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact144 («conditional_rule.sum-completely-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact1054 Shared02.fact151
    («conditional_rule.sum-countably-metacompact» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(CompactSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact142 («conditional_rule.sum-compact» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(ParacompactSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact141 («conditional_rule.sum-paracompact» (X := (ℚ)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : T0Space (sp26) :=
  propLogic184 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact538 Shared00.fact19
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : ¬(T1Space (sp26)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact548
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : ¬(T2Space (sp26)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact550
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(T25Space (sp26)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic187 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(RegularSpace (sp26)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic187 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : NormalSpace (sp26) :=
  propLogic184 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact544 Shared00.fact11
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic187 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : PreconnectedSpace (sp26) :=
  propLogic185 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact530 Shared00.fact14
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(TopologyByExample.PathPreconnectedSpace (sp26)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact5
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact6
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(LocallyConnectedSpace (sp26)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(LocallyPathConnectedSpace (sp26)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact24
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact26
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

private theorem condition370 : Nontrivial TopologyByExample.BingHBernsteinSpace := by
  have h684 : Nontrivial TopologyByExample.BingHBernsteinSpace := inferInstance
  exact h684

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  have _h685 : Nontrivial TopologyByExample.BingHBernsteinSpace := condition370
  propLogic110 _ _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact530 Shared00.fact14
    Shared02.fact540 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact371 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact31
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact28
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact32
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact34
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact29
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(DiscreteTopology (sp26)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact3
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact2
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact8
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic185 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared02.fact533 Shared00.fact16
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(CompactSpace (sp26)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact7
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(ParacompactSpace (sp26)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact22 Shared00.fact1
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(T0Space (sp45)) :=
  propLogic47 _ _ Shared00.fact22 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(T0Space (sp16)) :=
  propLogic97 _ _ _ fact385 («conditional_rule.sum-t0» (X := (TopologyByExample.ContinuumCube)) (Y
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(T1Space (sp45)) :=
  propLogic1 _ _ fact385 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(T1Space (sp16)) :=
  propLogic97 _ _ _ fact387 («conditional_rule.sum-t1» (X := (TopologyByExample.ContinuumCube)) (Y
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(T2Space (sp45)) :=
  propLogic1 _ _ fact387 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(T2Space (sp16)) :=
  propLogic97 _ _ _ fact389 («conditional_rule.sum-t2» (X := (TopologyByExample.ContinuumCube)) (Y
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(T25Space (sp45)) :=
  propLogic1 _ _ fact389 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : ¬(T25Space (sp16)) :=
  propLogic97 _ _ _ fact391 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  propLogic0 _ _ fact391 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic97 _ _ _ fact393 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : RegularSpace (sp45) :=
  propLogic81 _ _ _ Shared00.fact22 Shared00.fact27
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : RegularSpace (sp16) :=
  propLogic138 _ _ _ Shared00.fact266 fact395 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : CompletelyRegularSpace (sp45) :=
  propLogic61 _ _ _ Shared00.fact22 Shared00.fact13
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : CompletelyRegularSpace (sp16) :=
  propLogic138 _ _ _ Shared00.fact243 fact397 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : NormalSpace (sp45) :=
  propLogic81 _ _ _ Shared00.fact22 Shared00.fact11
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : NormalSpace (sp16) :=
  propLogic138 _ _ _ Shared00.fact260 fact399 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic100 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic100 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

private theorem condition403 : Nonempty TopologyByExample.ContinuumCube := by
  have h750 : Nonempty TopologyByExample.ContinuumCube := inferInstance
  exact h750

private theorem condition404 : Nonempty (sp45) := by
  have h752 : Nonempty (sp45) := inferInstance
  exact h752

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(PreconnectedSpace (sp16)) :=
  have _h751 : Nonempty TopologyByExample.ContinuumCube := condition403
  have _h753 : Nonempty (sp45) := condition404
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(TopologyByExample.PathPreconnectedSpace (sp16)) :=
  have _h756 : Nonempty TopologyByExample.ContinuumCube := condition403
  have _h757 : Nonempty (sp45) := condition404
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic0 _ _ fact406 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : LocallyConnectedSpace (sp45) :=
  propLogic81 _ _ _ Shared00.fact22 Shared00.fact23
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : LocallyConnectedSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact392 fact408 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic84 _ _ _ Shared00.fact22 Shared00.fact24
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic97 _ _ _ fact410 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic47 _ _ Shared00.fact22
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic97 _ _ _ fact412 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  propLogic0 _ _ fact405 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic8 _ _ _ fact409 fact406 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  have _h778 : Nonempty TopologyByExample.ContinuumCube := condition403
  have _h779 : Nonempty (sp45) := condition404
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic100 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic100 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic100 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic100 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic100 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(DiscreteTopology (sp16)) :=
  propLogic100 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic100 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic100 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic61 _ _ _ Shared00.fact22 Shared00.fact16
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : TopologyByExample.CountablyMetacompactSpace (sp16) :=
  propLogic138 _ _ _ Shared00.fact248 fact425 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(CompactSpace (sp45)) :=
  propLogic120 _ _ _ Shared00.fact22 Shared00.fact7
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(CompactSpace (sp16)) :=
  propLogic97 _ _ _ fact427 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(ParacompactSpace (sp45)) :=
  propLogic84 _ _ _ Shared00.fact22 Shared00.fact1
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(ParacompactSpace (sp16)) :=
  propLogic97 _ _ _ fact429 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(T0Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(T1Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(T2Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(T25Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : RegularSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact704 Shared00.fact27 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : CompletelyRegularSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact681 Shared00.fact13 («conditional_rule.sum-completely-regular» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : NormalSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact696 Shared00.fact11 («conditional_rule.sum-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : CompletelyNormalSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact676 Shared00.fact10 («conditional_rule.sum-completely-normal» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : PerfectlyNormalSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact675 Shared00.fact9 («conditional_rule.sum-perfectly-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition441 : Nonempty (WithTopology Bool ⊤) := by
  have h831 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h831
  have h830 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h831
    exact (inferInstance))
  exact h830

private theorem condition442 : Nonempty TopologyByExample.BingHBernsteinSpace := by
  have h833 : Nonempty TopologyByExample.BingHBernsteinSpace := inferInstance
  exact h833

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(PreconnectedSpace (sp54)) :=
  have _h832 : Nonempty (WithTopology Bool ⊤) := condition441
  have _h834 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(TopologyByExample.PathPreconnectedSpace (sp54)) :=
  have _h837 : Nonempty (WithTopology Bool ⊤) := condition441
  have _h838 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact444 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : LocallyConnectedSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact631 Shared00.fact23 («conditional_rule.sum-locally-connected» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(LocallyPathConnectedSpace (sp54)) :=
  propLogic93 _ _ _ Shared00.fact24 («conditional_rule.sum-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic93 _ _ _ Shared00.fact26 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic0 _ _ fact443 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic8 _ _ _ fact446 fact444 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  have _h853 : Nonempty (WithTopology Bool ⊤) := condition441
  have _h854 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic93 _ _ _ Shared00.fact28 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic93 _ _ _ Shared00.fact32 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(ZeroDimensionalSpace (sp54)) :=
  propLogic93 _ _ _ Shared00.fact34 («conditional_rule.sum-zero-dimensional» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  propLogic93 _ _ _ Shared00.fact29 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : ¬(DiscreteTopology (sp54)) :=
  propLogic93 _ _ _ Shared00.fact3 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic93 _ _ _ Shared00.fact2 («conditional_rule.sum-metrizable» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic93 _ _ _ Shared00.fact8 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact1180 Shared00.fact16
    («conditional_rule.sum-countably-metacompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(CompactSpace (sp54)) :=
  propLogic93 _ _ _ Shared00.fact7 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : ¬(ParacompactSpace (sp54)) :=
  propLogic93 _ _ _ Shared00.fact1 («conditional_rule.sum-paracompact» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : T0Space (sp61) :=
  propLogic137 _ _ _ Shared01.fact1119 Shared00.fact19 («conditional_rule.sum-t0» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : T1Space (sp61) :=
  propLogic137 _ _ _ Shared01.fact1105 Shared00.fact18 («conditional_rule.sum-t1» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : T2Space (sp61) :=
  propLogic137 _ _ _ Shared01.fact1104 Shared00.fact17 («conditional_rule.sum-t2» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : T25Space (sp61) :=
  propLogic137 _ _ _ Shared01.fact1123 Shared00.fact33 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : TopologyByExample.FunctionallyHausdorffSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact1103 Shared00.fact20
    («conditional_rule.sum-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : RegularSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact1091 Shared00.fact27 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : CompletelyRegularSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact1092 Shared00.fact13 («conditional_rule.sum-completely-regular»
    (X := (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : NormalSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact1111 Shared00.fact11 («conditional_rule.sum-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : CompletelyNormalSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact1090 Shared00.fact10 («conditional_rule.sum-completely-normal» (X
    := (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : PerfectlyNormalSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact1096 Shared00.fact9 («conditional_rule.sum-perfectly-normal» (X
    := (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition473 : Nonempty unitInterval := by
  have h899 : Nonempty unitInterval := inferInstance
  exact h899

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : ¬(PreconnectedSpace (sp61)) :=
  have _h900 : Nonempty unitInterval := condition473
  have _h901 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  have _h904 : Nonempty unitInterval := condition473
  have _h905 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact475 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : LocallyConnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact1109 Shared00.fact23 («conditional_rule.sum-locally-connected» (X
    := (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : ¬(LocallyPathConnectedSpace (sp61)) :=
  propLogic93 _ _ _ Shared00.fact24 («conditional_rule.sum-locally-path-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic93 _ _ _ Shared00.fact26 («conditional_rule.sum-locally-arc-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic0 _ _ fact474 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact1121 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic12 _ _ _ fact464 fact481 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  have _h922 : Nonempty unitInterval := condition473
  have _h923 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : ¬(TotallyDisconnectedSpace (sp61)) :=
  propLogic93 _ _ _ Shared00.fact28 («conditional_rule.sum-totally-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : ¬(TotallySeparatedSpace (sp61)) :=
  propLogic93 _ _ _ Shared00.fact32 («conditional_rule.sum-totally-separated» (X := (unitInterval))
    (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(ZeroDimensionalSpace (sp61)) :=
  propLogic93 _ _ _ Shared00.fact34 («conditional_rule.sum-zero-dimensional» (X := (unitInterval))
    (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  propLogic93 _ _ _ Shared00.fact29 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : ¬(DiscreteTopology (sp61)) :=
  propLogic93 _ _ _ Shared00.fact3 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic93 _ _ _ Shared00.fact2 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic93 _ _ _ Shared00.fact8 («conditional_rule.sum-completely-metrizable» (X :=
    (unitInterval)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : TopologyByExample.CountablyMetacompactSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact1098 Shared00.fact16
    («conditional_rule.sum-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : ¬(CompactSpace (sp61)) :=
  propLogic93 _ _ _ Shared00.fact7 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : ¬(ParacompactSpace (sp61)) :=
  propLogic93 _ _ _ Shared00.fact1 («conditional_rule.sum-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : T0Space (sp23) :=
  propLogic184 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1029 Shared00.fact19
    («conditional_rule.wedge-t0» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : ¬(T1Space (sp23)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1041
    («conditional_rule.wedge-t1» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(T2Space (sp23)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1042
    («conditional_rule.wedge-t2» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(T25Space (sp23)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1046
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic187 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(RegularSpace (sp23)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(CompletelyRegularSpace (sp23)) :=
  propLogic187 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : NormalSpace (sp23) :=
  propLogic184 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1037 Shared00.fact11
    («conditional_rule.wedge-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic187 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1012
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1013
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : PreconnectedSpace (sp23) :=
  propLogic185 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1022 Shared00.fact14
    («conditional_rule.wedge-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(TopologyByExample.PathPreconnectedSpace (sp23)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact5
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact6
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : LocallyConnectedSpace (sp23) :=
  propLogic184 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1035 Shared00.fact23
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact24
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact26
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  have _h978 : Nontrivial TopologyByExample.BingHBernsteinSpace := condition370
  propLogic110 _ _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1022 Shared00.fact14
    Shared03.fact1032 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic1 _ _ fact510 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact31
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1044
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact28
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact32
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact34
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact29
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : ¬(DiscreteTopology (sp23)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact3
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact2
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact8
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic185 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared03.fact1025 Shared00.fact16
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(CompactSpace (sp23)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact7
    («conditional_rule.wedge-compact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(ParacompactSpace (sp23)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1031 Shared00.fact22 Shared00.fact1
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : TopologyByExample.HasClosedPoint (sp45) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(T0Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact524 fact385 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(T1Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact524 fact387 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(T2Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact524 fact389 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(T25Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact524 fact391 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic71 _ _ _ _ _ Shared02.fact384 fact524 fact393
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : RegularSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact266 fact395
    («conditional_rule.wedge-regular» (X := (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : CompletelyRegularSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact243 fact397
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : NormalSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact260 fact399
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 fact524 Shared02.fact387
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact238
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : PreconnectedSpace (sp45) :=
  propLogic61 _ _ _ Shared00.fact22 Shared00.fact14
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : PreconnectedSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact245 fact535
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  propLogic84 _ _ _ Shared00.fact22 Shared00.fact5
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(TopologyByExample.PathPreconnectedSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact524 fact537 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic120 _ _ _ Shared00.fact22 Shared00.fact6
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic71 _ _ _ _ _ Shared02.fact384 fact524 fact539 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : LocallyConnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact524 Shared02.fact392 fact408
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact524 fact410
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact524 fact412
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic24 _ _ Shared00.fact22 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic1 _ _ fact544 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp45)))

private theorem condition546 : Nontrivial TopologyByExample.ContinuumCube := by
  have h1051 : Nontrivial TopologyByExample.ContinuumCube := inferInstance
  exact h1051

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  have _h1052 : Nontrivial TopologyByExample.ContinuumCube := condition546
  propLogic69 _ _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact245 fact535 fact545
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic1 _ _ fact547 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact262
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact268
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact267
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact269
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact271
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact524 Shared01.fact653
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : ¬(DiscreteTopology (sp5)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact239
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact240
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : TopologyByExample.CountablyMetacompactSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 fact524 Shared00.fact248 fact425
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : ¬(CompactSpace (sp5)) :=
  propLogic71 _ _ _ _ _ Shared02.fact384 fact524 fact427 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(ParacompactSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact524 fact429 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.ContinuumCube)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : T0Space (sp22) :=
  propLogic184 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared01.fact657 Shared00.fact19
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : T1Space (sp22) :=
  propLogic184 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared02.fact382 Shared00.fact18
    («conditional_rule.wedge-t1» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : T2Space (sp22) :=
  propLogic184 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared02.fact381 Shared00.fact17
    («conditional_rule.wedge-t2» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : T25Space (sp22) :=
  propLogic184 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact270 Shared00.fact33
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : TopologyByExample.FunctionallyHausdorffSpace (sp22) :=
  propLogic185 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact254 Shared00.fact20
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : RegularSpace (sp22) :=
  propLogic184 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact266 Shared00.fact27
    («conditional_rule.wedge-regular» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : CompletelyRegularSpace (sp22) :=
  propLogic185 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact243 Shared00.fact13
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : NormalSpace (sp22) :=
  propLogic184 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact260 Shared00.fact11
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic187 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared02.fact387
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic186 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact238
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : PreconnectedSpace (sp22) :=
  propLogic185 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact245 Shared00.fact14
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(TopologyByExample.PathPreconnectedSpace (sp22)) :=
  propLogic191 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact5
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(TopologyByExample.ArcConnectedSpace (sp22)) :=
  propLogic192 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact6
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : LocallyConnectedSpace (sp22) :=
  propLogic184 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared02.fact392 Shared00.fact23
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic191 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact24
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic191 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact26
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  have _h1113 : Nontrivial TopologyByExample.BingHBernsteinSpace := condition370
  propLogic110 _ _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact245 Shared00.fact14
    Shared00.fact263 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact577 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic191 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact31
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic186 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact268
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic191 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact28
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic191 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact32
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic191 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact34
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic191 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact29
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(DiscreteTopology (sp22)) :=
  propLogic192 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact3
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic191 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact2
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic192 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact8
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : TopologyByExample.CountablyMetacompactSpace (sp22) :=
  propLogic185 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact248 Shared00.fact16
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(CompactSpace (sp22)) :=
  propLogic192 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact7
    («conditional_rule.wedge-compact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(ParacompactSpace (sp22)) :=
  propLogic191 _ _ _ _ _ Shared02.fact384 Shared00.fact22 Shared00.fact1
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(T0Space (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact385 («conditional_rule.wedge-t0» (X :=
    (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(T1Space (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact387 («conditional_rule.wedge-t1» (X :=
    (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : ¬(T2Space (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact389 («conditional_rule.wedge-t2» (X :=
    (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(T25Space (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact391 («conditional_rule.wedge-urysohn» (X :=
    (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact524 fact393
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(RegularSpace (sp14)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact524 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 fact524 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : NormalSpace (sp14) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact524 Shared01.fact1021 fact399
    («conditional_rule.wedge-normal» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : CompletelyNormalSpace (sp45) :=
  propLogic61 _ _ _ Shared00.fact22 Shared00.fact10
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : CompletelyNormalSpace (sp14) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact524 Shared01.fact1015 fact599
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact524 Shared01.fact1033
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : PreconnectedSpace (sp14) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact524 Shared01.fact1020 fact535
    («conditional_rule.wedge-connected» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(TopologyByExample.PathPreconnectedSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact537 («conditional_rule.wedge-path-connected»
    (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact524 fact539 («conditional_rule.wedge-arc-connected»
    (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : LocallyConnectedSpace (sp14) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact524 Shared01.fact1024 fact408
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact410
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact412
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  propLogic47 _ _ Shared00.fact22 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected»
    (X := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact608
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  propLogic8 _ _ _ fact605 fact609 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic8 _ _ _ fact605 fact603 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic47 _ _ Shared00.fact22
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact612
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic0 _ _ fact612 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact614
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic1 _ _ fact614 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact616
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic47 _ _ Shared00.fact22 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact618
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic0 _ _ fact385 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact620 («conditional_rule.wedge-scattered» (X
    := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : ¬(DiscreteTopology (sp45)) :=
  propLogic0 _ _ fact618 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : ¬(DiscreteTopology (sp14)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact524 fact622 («conditional_rule.wedge-discrete» (X :=
    (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic0 _ _ fact429 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact624 («conditional_rule.wedge-metrizable» (X
    := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic8 _ _ _ fact408 fact410 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact524 fact626
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : TopologyByExample.CountablyMetacompactSpace (sp14) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact524 Shared01.fact1025 fact425
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : ¬(CompactSpace (sp14)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact524 fact427 («conditional_rule.wedge-compact» (X :=
    (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(ParacompactSpace (sp14)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact524 fact429 («conditional_rule.wedge-paracompact» (X
    := (Prop)) (Y := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : T0Space (sp44) :=
  propLogic151 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1003 Shared00.fact19
    («conditional_rule.wedge-t0» (X := (Prop)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(T1Space (sp44)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (Prop)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(T2Space (sp44)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1005
    («conditional_rule.wedge-t2» (X := (Prop)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(T25Space (sp44)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  propLogic156 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(RegularSpace (sp44)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (Prop)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic156 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : NormalSpace (sp44) :=
  propLogic151 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1021 Shared00.fact11
    («conditional_rule.wedge-normal» (X := (Prop)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : CompletelyNormalSpace (sp44) :=
  propLogic152 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1015 Shared00.fact10
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1033
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : PreconnectedSpace (sp44) :=
  propLogic152 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1020 Shared00.fact14
    («conditional_rule.wedge-connected» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(TopologyByExample.PathPreconnectedSpace (sp44)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact5
    («conditional_rule.wedge-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(TopologyByExample.ArcConnectedSpace (sp44)) :=
  propLogic155 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact6
    («conditional_rule.wedge-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : LocallyConnectedSpace (sp44) :=
  propLogic151 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1024 Shared00.fact23
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(LocallyPathConnectedSpace (sp44)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact24
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact26
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact31
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic8 _ _ _ fact644 fact647 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic8 _ _ _ fact644 fact642 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact28
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact32
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : ¬(ZeroDimensionalSpace (sp44)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact34
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact29
    («conditional_rule.wedge-scattered» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(DiscreteTopology (sp44)) :=
  propLogic155 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact3
    («conditional_rule.wedge-discrete» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact2
    («conditional_rule.wedge-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic155 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact8
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic152 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared01.fact1025 Shared00.fact16
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(CompactSpace (sp44)) :=
  propLogic155 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact7
    («conditional_rule.wedge-compact» (X := (Prop)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(ParacompactSpace (sp44)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 Shared00.fact22 Shared00.fact1
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : T0Space (sp35) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact162 Shared00.fact133
    («conditional_rule.wedge-t0» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : T1Space (sp35) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact167 Shared03.fact411
    («conditional_rule.wedge-t1» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : T2Space (sp35) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact176 Shared03.fact410
    («conditional_rule.wedge-t2» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : T25Space (sp35) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact192 Shared00.fact682
    («conditional_rule.wedge-urysohn» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : TopologyByExample.FunctionallyHausdorffSpace (sp35) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact163 Shared00.fact673
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : RegularSpace (sp35) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact366 Shared02.fact921
    («conditional_rule.wedge-regular» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : CompletelyRegularSpace (sp35) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact346 Shared02.fact922
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : NormalSpace (sp35) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact363 Shared03.fact469
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : CompletelyNormalSpace (sp35) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact344 Shared03.fact430
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : PreconnectedSpace (sp35) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact351 Shared03.fact439
    («conditional_rule.wedge-connected» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : LocallyConnectedSpace (sp35) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact178 Shared03.fact420
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.LongLine)))

private theorem condition677 : Nontrivial TopologyByExample.LongLine := by
  have h1314 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h1314

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  have _h1315 : Nontrivial TopologyByExample.LongLine := condition677
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact351 Shared03.fact439
    Shared00.fact174 («conditional_rule.wedge-not-biconnected-left» (X := (sp71)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact678 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(DiscreteTopology (sp35)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared00.fact158 Shared03.fact449
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(CompactSpace (sp35)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : ¬(ParacompactSpace (sp35)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact413 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : PerfectlyNormalSpace (sp45) :=
  propLogic81 _ _ _ Shared00.fact22 Shared00.fact9
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : T0Space (sp40) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1119 Shared00.fact19
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : T1Space (sp40) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1105 Shared00.fact18
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : T2Space (sp40) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1104 Shared00.fact17
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : T25Space (sp40) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1123 Shared00.fact33
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : TopologyByExample.FunctionallyHausdorffSpace (sp40) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1103 Shared00.fact20
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : RegularSpace (sp40) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1091 Shared00.fact27
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : CompletelyRegularSpace (sp40) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1092 Shared00.fact13
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : NormalSpace (sp40) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1111 Shared00.fact11
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : CompletelyNormalSpace (sp40) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1090 Shared00.fact10
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : PerfectlyNormalSpace (sp40) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1096 Shared00.fact9
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : PreconnectedSpace (sp40) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1094 Shared00.fact14
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(TopologyByExample.PathPreconnectedSpace (sp40)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact5
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact6
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : LocallyConnectedSpace (sp40) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1109 Shared00.fact23
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact24
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact26
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  have _h1378 : Nontrivial TopologyByExample.BingHBernsteinSpace := condition370
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1094 Shared00.fact14
    Shared01.fact1108 («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact709 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact31
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact28
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact32
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact34
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact29
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(DiscreteTopology (sp40)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact3
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact2
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact8
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared01.fact1098 Shared00.fact16
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : ¬(CompactSpace (sp40)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact7
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(ParacompactSpace (sp40)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared00.fact22 Shared00.fact1
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

private theorem fact723 : TopologyByExample.HasClosedPoint (sp52) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : ¬(T0Space (sp21)) :=
  propLogic47 _ _ fact723 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : ¬(T1Space (sp21)) :=
  propLogic1 _ _ fact724 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : TopologyByExample.PathPreconnectedSpace (sp52) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : TopologyByExample.PathPreconnectedSpace (sp21) :=
  propLogic45 _ _ _ fact723 fact726 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic24 _ _ fact723 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(T2Space (sp21)) :=
  propLogic10 _ _ _ fact727 fact728 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(T25Space (sp21)) :=
  propLogic1 _ _ fact729 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic0 _ _ fact730 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : RegularSpace (sp52) :=
  propLogic4 _ _ Shared00.fact27 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : RegularSpace (sp21) :=
  propLogic45 _ _ _ fact723 fact732 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : CompletelyRegularSpace (sp52) :=
  propLogic105 _ _ Shared00.fact13 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : CompletelyRegularSpace (sp21) :=
  propLogic43 _ _ _ fact723 fact734 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : NormalSpace (sp52) :=
  propLogic80 _ _ _ Shared00.fact11 Shared00.fact15
    («conditional_rule.uniform-cone-normal-countably-paracompact» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : NormalSpace (sp21) :=
  propLogic45 _ _ _ fact723 fact736 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : PerfectlyNormalSpace (sp52) :=
  propLogic14 _ _ Shared00.fact9 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : CompletelyNormalSpace (sp52) :=
  propLogic3 _ _ fact738 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : CompletelyNormalSpace (sp21) :=
  propLogic43 _ _ _ fact723 fact739 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : PerfectlyNormalSpace (sp21) :=
  propLogic45 _ _ _ fact723 fact738 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : PreconnectedSpace (sp52) :=
  propLogic3 _ _ fact726 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : PreconnectedSpace (sp21) :=
  propLogic43 _ _ _ fact723 fact742 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : LocallyConnectedSpace (sp52) :=
  propLogic4 _ _ Shared00.fact23 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : LocallyConnectedSpace (sp21) :=
  propLogic45 _ _ _ fact723 fact744 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : ¬(LocallyPathConnectedSpace (sp52)) :=
  propLogic32 _ _ Shared00.fact24
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic46 _ _ _ fact723 fact746
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic47 _ _ fact723 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  propLogic24 _ _ fact723 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact749 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic47 _ _ fact723 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic47 _ _ fact723 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic0 _ _ fact752 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic1 _ _ fact729 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic47 _ _ fact723 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic0 _ _ fact724 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(WeaklyLocallyCompactSpace (sp52)) :=
  propLogic107 _ _ Shared00.fact7 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : ¬(WeaklyLocallyCompactSpace (sp21)) :=
  propLogic46 _ _ _ fact723 fact757
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(DiscreteTopology (sp21)) :=
  propLogic0 _ _ fact758 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(ParacompactSpace (sp52)) :=
  propLogic13 _ _ Shared00.fact1 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(ParacompactSpace (sp21)) :=
  propLogic46 _ _ _ fact723 fact760 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic0 _ _ fact761 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic8 _ _ _ fact745 fact747 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : TopologyByExample.CountablyMetacompactSpace (sp52) :=
  propLogic105 _ _ Shared00.fact16 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic43 _ _ _ fact723 fact764
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(CompactSpace (sp52)) :=
  propLogic32 _ _ Shared00.fact7 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(CompactSpace (sp21)) :=
  propLogic44 _ _ _ fact723 fact766 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : T0Space (sp52) :=
  propLogic105 _ _ Shared00.fact19 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : T0Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact723 Shared01.fact657 fact768
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : T1Space (sp52) :=
  propLogic105 _ _ Shared00.fact18 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : T1Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact723 Shared02.fact382 fact770
    («conditional_rule.wedge-t1» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : T2Space (sp52) :=
  propLogic4 _ _ Shared00.fact17 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : T2Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact723 Shared02.fact381 fact772
    («conditional_rule.wedge-t2» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : T25Space (sp52) :=
  propLogic105 _ _ Shared00.fact33 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : T25Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact270 fact774
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : TopologyByExample.FunctionallyHausdorffSpace (sp52) :=
  propLogic105 _ _ Shared00.fact20 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : TopologyByExample.FunctionallyHausdorffSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact254 fact776
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : RegularSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact266 fact732
    («conditional_rule.wedge-regular» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : CompletelyRegularSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact243 fact734
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : NormalSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact260 fact736
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 fact723 Shared02.fact387
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact238
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : PreconnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact245 fact742
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : TopologyByExample.PathPreconnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact244 fact726
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : TopologyByExample.ArcConnectedSpace (sp52) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : TopologyByExample.ArcConnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 fact723 Shared02.fact385 fact785
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : LocallyConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 fact723 Shared02.fact392 fact744
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact723 fact746
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic0 _ _ fact746 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact723 fact789
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  have _h1545 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic1 _ _ fact791 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  have _h1548 : Nontrivial TopologyByExample.ContinuumCube := condition546
  propLogic69 _ _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact245 fact742 fact792
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact793 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact262
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact268
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact267
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact269
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact271
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact723 Shared01.fact653
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(DiscreteTopology (sp10)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact239
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact240
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 fact723 Shared00.fact248 fact764
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(CompactSpace (sp10)) :=
  propLogic71 _ _ _ _ _ Shared02.fact384 fact723 fact766 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(ParacompactSpace (sp10)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 fact723 fact760 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.ContinuumCube)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(T0Space (sp20)) :=
  propLogic47 _ _ fact723 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(T1Space (sp20)) :=
  propLogic1 _ _ fact807 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(T2Space (sp20)) :=
  propLogic1 _ _ fact808 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(T25Space (sp20)) :=
  propLogic1 _ _ fact809 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic0 _ _ fact810 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : RegularSpace (sp20) :=
  propLogic45 _ _ _ fact723 fact732 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : CompletelyRegularSpace (sp20) :=
  propLogic43 _ _ _ fact723 fact734 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : NormalSpace (sp20) :=
  propLogic45 _ _ _ fact723 fact736 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : CompletelyNormalSpace (sp20) :=
  propLogic43 _ _ _ fact723 fact739 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : PerfectlyNormalSpace (sp20) :=
  propLogic45 _ _ _ fact723 fact738 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : PreconnectedSpace (sp20) :=
  propLogic43 _ _ _ fact723 fact742 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : TopologyByExample.PathPreconnectedSpace (sp20) :=
  propLogic45 _ _ _ fact723 fact726 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : TopologyByExample.ArcConnectedSpace (sp20) :=
  propLogic43 _ _ _ fact723 fact785 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : LocallyConnectedSpace (sp20) :=
  propLogic45 _ _ _ fact723 fact744 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic46 _ _ _ fact723 fact746
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic47 _ _ fact723 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic24 _ _ fact723 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact823 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(TopologyByExample.StronglyConnectedSpace (sp20)) :=
  propLogic47 _ _ fact723 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic47 _ _ fact723 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic0 _ _ fact826 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic1 _ _ fact827 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic47 _ _ fact723 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic0 _ _ fact807 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp20)))

private theorem fact831 : ¬(WeaklyLocallyCompactSpace (sp20)) :=
  propLogic46 _ _ _ fact723 fact757
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : ¬(DiscreteTopology (sp20)) :=
  propLogic0 _ _ fact831 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(ParacompactSpace (sp20)) :=
  propLogic46 _ _ _ fact723 fact760 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic0 _ _ fact833 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic8 _ _ _ fact820 fact821 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic43 _ _ _ fact723 fact764
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(CompactSpace (sp20)) :=
  propLogic44 _ _ _ fact723 fact766 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  have _h1639 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(Subsingleton (sp52)) :=
  propLogic1 _ _ fact791 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  propLogic48 _ _ _ fact726 fact839 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic32 _ _ Shared00.fact2 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(DiscreteTopology (sp52)) :=
  propLogic0 _ _ fact841 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic9 _ _ _ fact742 fact842 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic1 _ _ fact843 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : ¬(ZeroDimensionalSpace (sp52)) :=
  have _h1654 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  have _h1657 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic32 _ _ Shared00.fact8 («conditional_rule.uniform-cone-completely-metrizable-reflection»
    (X := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(T0Space (sp60)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(T1Space (sp60)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(T2Space (sp60)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(T25Space (sp60)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : RegularSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact704 Shared02.fact160 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : CompletelyRegularSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact681 Shared02.fact149 («conditional_rule.sum-completely-regular»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : NormalSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact696 Shared02.fact147 («conditional_rule.sum-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : CompletelyNormalSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact676 Shared02.fact146 («conditional_rule.sum-completely-normal» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : PerfectlyNormalSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact675 Shared02.fact145 («conditional_rule.sum-perfectly-normal» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(PreconnectedSpace (sp60)) :=
  have _h1682 : Nonempty (WithTopology Bool ⊤) := condition441
  have _h1683 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  have _h1686 : Nonempty (WithTopology Bool ⊤) := condition441
  have _h1687 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact859 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : LocallyConnectedSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact631 Shared02.fact159 («conditional_rule.sum-locally-connected» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : LocallyPathConnectedSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact630 Shared02.fact138
    («conditional_rule.sum-locally-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic0 _ _ fact858 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic8 _ _ _ fact861 fact859 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  have _h1702 : Nonempty (WithTopology Bool ⊤) := condition441
  have _h1703 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact165 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(TotallyDisconnectedSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact164 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(TotallySeparatedSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact166 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(ZeroDimensionalSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact168 («conditional_rule.sum-zero-dimensional» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact161 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : ¬(DiscreteTopology (sp60)) :=
  propLogic93 _ _ _ Shared02.fact152 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact143 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact144 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact1180 Shared02.fact151
    («conditional_rule.sum-countably-metacompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(CompactSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact142 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(ParacompactSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact141 («conditional_rule.sum-paracompact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(T0Space (sp56)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(T1Space (sp56)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(T2Space (sp56)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : ¬(T25Space (sp56)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : RegularSpace (sp56) :=
  propLogic137 _ _ _ Shared03.fact821 Shared02.fact160 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : CompletelyRegularSpace (sp56) :=
  propLogic137 _ _ _ Shared01.fact180 Shared02.fact149 («conditional_rule.sum-completely-regular»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : NormalSpace (sp56) :=
  propLogic137 _ _ _ Shared01.fact220 Shared02.fact147 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : CompletelyNormalSpace (sp56) :=
  propLogic137 _ _ _ Shared01.fact179 Shared02.fact146 («conditional_rule.sum-completely-normal» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : PerfectlyNormalSpace (sp56) :=
  propLogic137 _ _ _ Shared01.fact224 Shared02.fact145 («conditional_rule.sum-perfectly-normal» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition888 : Nonempty ℝ := by
  have h1749 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h1749

private theorem condition889 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h1750 : Nonempty ℝ := condition888
  let : Nonempty ℝ := h1750
  have h1751 : Nonempty (WithTopology Bool ⊤) := condition441
  let : Nonempty (WithTopology Bool ⊤) := h1751
  have h1748 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h1748

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(PreconnectedSpace (sp56)) :=
  have _h1752 : Nonempty (ℝ × WithTopology Bool ⊤) := condition889
  have _h1753 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(TopologyByExample.PathPreconnectedSpace (sp56)) :=
  have _h1756 : Nonempty (ℝ × WithTopology Bool ⊤) := condition889
  have _h1757 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact891 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : LocallyConnectedSpace (sp56) :=
  propLogic137 _ _ _ Shared01.fact209 Shared02.fact159 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : LocallyPathConnectedSpace (sp56) :=
  propLogic137 _ _ _ Shared01.fact210 Shared02.fact138
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : TopologyByExample.LocallyArcConnectedSpace (sp56) :=
  propLogic137 _ _ _ Shared01.fact205 Shared02.fact158
    («conditional_rule.sum-locally-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic0 _ _ fact890 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : ¬(TopologyByExample.HasCountableDispersionSet (sp56)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic1 _ _ fact897 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  have _h1774 : Nonempty (ℝ × WithTopology Bool ⊤) := condition889
  have _h1775 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic93 _ _ _ Shared02.fact165 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic93 _ _ _ Shared02.fact164 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic93 _ _ _ Shared02.fact166 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : ¬(ZeroDimensionalSpace (sp56)) :=
  propLogic93 _ _ _ Shared02.fact168 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  propLogic93 _ _ _ Shared02.fact161 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : ¬(DiscreteTopology (sp56)) :=
  propLogic93 _ _ _ Shared02.fact152 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic93 _ _ _ Shared02.fact143 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic93 _ _ _ Shared02.fact144 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic137 _ _ _ Shared01.fact190 Shared02.fact151
    («conditional_rule.sum-countably-metacompact» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(CompactSpace (sp56)) :=
  propLogic93 _ _ _ Shared02.fact142 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(ParacompactSpace (sp56)) :=
  propLogic93 _ _ _ Shared02.fact141 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : T0Space (sp51) :=
  propLogic178 _ _ Shared02.fact154 Shared02.fact154 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : T1Space (sp51) :=
  propLogic178 _ _ Shared02.fact153 Shared02.fact153 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : T2Space (sp51) :=
  propLogic178 _ _ Shared02.fact136 Shared02.fact136 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : T25Space (sp51) :=
  propLogic178 _ _ Shared02.fact167 Shared02.fact167 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : TopologyByExample.FunctionallyHausdorffSpace (sp51) :=
  propLogic178 _ _ Shared02.fact155 Shared02.fact155 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : RegularSpace (sp51) :=
  propLogic178 _ _ Shared02.fact160 Shared02.fact160 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : CompletelyRegularSpace (sp51) :=
  propLogic178 _ _ Shared02.fact149 Shared02.fact149 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : NormalSpace (sp51) :=
  propLogic178 _ _ Shared02.fact147 Shared02.fact147 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : CompletelyNormalSpace (sp51) :=
  propLogic178 _ _ Shared02.fact146 Shared02.fact146 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : PerfectlyNormalSpace (sp51) :=
  propLogic178 _ _ Shared02.fact145 Shared02.fact145 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(PreconnectedSpace (sp51)) :=
  have _h1820 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h1821 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.BingHArcSpace)) (Y
    := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(TopologyByExample.PathPreconnectedSpace (sp51)) :=
  have _h1824 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h1825 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.BingHArcSpace))
    (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  propLogic0 _ _ fact922 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : LocallyConnectedSpace (sp51) :=
  propLogic178 _ _ Shared02.fact159 Shared02.fact159 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : LocallyPathConnectedSpace (sp51) :=
  propLogic178 _ _ Shared02.fact138 Shared02.fact138 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : TopologyByExample.LocallyArcConnectedSpace (sp51) :=
  propLogic178 _ _ Shared02.fact158 Shared02.fact158 («conditional_rule.sum-locally-arc-connected»
    (X := (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic0 _ _ fact921 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact165 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic12 _ _ _ fact912 fact928 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  have _h1842 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h1843 : Nonempty TopologyByExample.BingHArcSpace := condition333
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : ¬(TotallyDisconnectedSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact164 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact166 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(ZeroDimensionalSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact168 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact161 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(DiscreteTopology (sp51)) :=
  propLogic179 _ _ Shared02.fact152 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact143 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact144 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : TopologyByExample.CountablyMetacompactSpace (sp51) :=
  propLogic178 _ _ Shared02.fact151 Shared02.fact151 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(CompactSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact142 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : ¬(ParacompactSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact141 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : T0Space (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)) :=
  propLogic14 _ _ Shared03.fact38 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : T0Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact941 Shared00.fact133 fact942
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition944 : Nonempty TopologyByExample.Butterfly := by
  have h1873 : Nonempty TopologyByExample.Butterfly := inferInstance
  exact h1873

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : ¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h1874 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(T1Space (sp12)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact941 fact945 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : ¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h1879 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(T2Space (sp12)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact941 fact947 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h1884 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : ¬(T25Space (sp12)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact941 fact949 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))) :=
  have _h1889 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 fact941 fact951
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h1894 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(RegularSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact941 fact953 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h1899 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 fact941 fact955
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : NormalSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact469 fact957
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)) :=
  propLogic14 _ _ Shared03.fact14 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : CompletelyNormalSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact430 fact959
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact941 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : PreconnectedSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact439 fact962
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : TopologyByExample.PathPreconnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact438 fact964
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)) :=
  propLogic91 _ _ _ Shared03.fact3 Shared03.fact40
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : TopologyByExample.ArcConnectedSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact1220 fact966
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)) :=
  propLogic14 _ _ Shared03.fact33 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : LocallyConnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact420 fact968
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)) :=
  propLogic14 _ _ Shared03.fact32 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : LocallyPathConnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact419 fact970
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)) :=
  propLogic90 _ _ _ Shared03.fact2 fact966 («conditional_rule.open-extension-locally-arc-connected»
    (X := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : TopologyByExample.LocallyArcConnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact418 fact972
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

private theorem fact974 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  propLogic62 _ _ Shared03.fact39 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  have _h1939 : Nontrivial TopologyByExample.LongLine := condition677
  propLogic69 _ _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact439 fact962 fact974
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact975 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact941 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact941 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact941 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact941 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact941 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact941 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(DiscreteTopology (sp12)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact941 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact941 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact941 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

private theorem fact986 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)) :=
  propLogic3 _ _ fact986 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact449 fact987
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(CompactSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(ParacompactSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact941 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(T0Space (sp59)) :=
  have _h1972 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h1973 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(T1Space (sp59)) :=
  have _h1976 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h1977 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(T2Space (sp59)) :=
  have _h1980 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h1981 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(T25Space (sp59)) :=
  have _h1984 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h1985 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  have _h1988 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h1989 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : RegularSpace (sp59) :=
  propLogic5 _ _ _ Shared02.fact160 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.BingHArcSpace)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : CompletelyRegularSpace (sp59) :=
  propLogic5 _ _ _ Shared02.fact149 Shared03.fact681 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (TopologyByExample.BingHArcSpace))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : NormalSpace (sp59) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ Shared02.fact147 Shared02.fact150 Shared03.fact689
    Shared03.fact704 Shared03.fact825
    («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : CompletelyNormalSpace (sp59) :=
  have _h1998 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic43 _ _ _ Shared03.fact596 Shared02.fact146
    («conditional_rule.product-indiscrete-completely-normal» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : PerfectlyNormalSpace (sp59) :=
  have _h2001 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic45 _ _ _ Shared03.fact596 Shared02.fact145
    («conditional_rule.product-indiscrete-perfectly-normal» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : PreconnectedSpace (sp59) :=
  propLogic5 _ _ _ Shared02.fact137 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.BingHArcSpace)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : TopologyByExample.PathPreconnectedSpace (sp59) :=
  propLogic5 _ _ _ Shared02.fact139 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.BingHArcSpace)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : TopologyByExample.ArcConnectedSpace (sp59) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared02.fact140 Shared02.fact165
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : LocallyConnectedSpace (sp59) :=
  propLogic5 _ _ _ Shared02.fact159 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.BingHArcSpace))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : LocallyPathConnectedSpace (sp59) :=
  propLogic5 _ _ _ Shared02.fact138 Shared03.fact630 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

private theorem condition1006 : Nontrivial TopologyByExample.BingHArcSpace := by
  have h2014 : Nontrivial TopologyByExample.BingHArcSpace := inferInstance
  exact h2014

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : TopologyByExample.LocallyArcConnectedSpace (sp59) :=
  have _h2015 : Nontrivial TopologyByExample.BingHArcSpace := condition1006
  propLogic131 _ _ _ _ Shared02.fact140 Shared02.fact158 Shared03.fact596
    («conditional_rule.product-locally-arc-connected-indiscrete» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

private theorem fact1008 : ¬(Subsingleton TopologyByExample.BingHArcSpace) :=
  propLogic1 _ _ Shared02.fact152 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic167 _ _ _ fact1008 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact1009 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  have _h2024 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h2025 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic100 _ _ _ Shared02.fact163 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  have _h2028 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h2029 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic100 _ _ _ Shared02.fact165 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(TotallyDisconnectedSpace (sp59)) :=
  have _h2032 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h2033 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic100 _ _ _ Shared02.fact164 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(TotallySeparatedSpace (sp59)) :=
  have _h2036 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h2037 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic100 _ _ _ Shared02.fact166 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(ZeroDimensionalSpace (sp59)) :=
  have _h2040 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h2041 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic100 _ _ _ Shared02.fact168 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  have _h2044 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h2045 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic100 _ _ _ Shared02.fact161 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(DiscreteTopology (sp59)) :=
  have _h2048 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic28 _ _ Shared02.fact152 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  have _h2051 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h2052 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic100 _ _ _ Shared02.fact143 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  have _h2055 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h2056 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic100 _ _ _ Shared02.fact144 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic172 _ _ _ _ _ Shared02.fact151 Shared03.fact689
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(CompactSpace (sp59)) :=
  have _h2061 : Nonempty TopologyByExample.BingHArcSpace := condition333
  have _h2062 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic100 _ _ _ Shared02.fact142 («conditional_rule.product-compact» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : ¬(ParacompactSpace (sp59)) :=
  have _h2065 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic28 _ _ Shared02.fact141 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.BingHArcSpace)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : T0Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact19 Shared02.fact1055
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : T1Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact18 Shared02.fact1038
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : T2Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact17 Shared02.fact1046
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : T25Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact33 Shared02.fact1057
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : TopologyByExample.FunctionallyHausdorffSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact20 Shared02.fact1036
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : RegularSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact27 Shared02.fact1027
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : CompletelyRegularSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact13 Shared02.fact1028
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BingHBernsteinSpace)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : NormalSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact11 Shared02.fact1047
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : CompletelyNormalSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact10 Shared02.fact1026
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BingHBernsteinSpace)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : PerfectlyNormalSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact9 Shared02.fact1025
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : PreconnectedSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact14 Shared02.fact1029
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TopologyByExample.PathPreconnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact5
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact6
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(LocallyConnectedSpace (sp15)) :=
  propLogic125 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared02.fact1032
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BingHBernsteinSpace)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact24
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact26
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem condition1039 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := by
  have h2100 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := inferInstance
  exact h2100

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  have _h2101 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := condition1039
  propLogic69 _ _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact14 Shared02.fact1029
    Shared00.fact25 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic1 _ _ fact1040 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact31
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BingHBernsteinSpace)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : TopologyByExample.TotallyPathDisconnectedSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact0 Shared02.fact1037
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact28
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact32
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BingHBernsteinSpace)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact34
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact29
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : ¬(DiscreteTopology (sp15)) :=
  propLogic150 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact3
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact2
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact8
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : TopologyByExample.CountablyMetacompactSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact16 Shared02.fact1031
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(CompactSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact7
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(ParacompactSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 Shared02.fact1040 Shared00.fact1
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : T0Space (sp43) :=
  propLogic178 _ _ Shared00.fact19 Shared00.fact19 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : T1Space (sp43) :=
  propLogic178 _ _ Shared00.fact18 Shared00.fact18 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : T2Space (sp43) :=
  propLogic178 _ _ Shared00.fact17 Shared00.fact17 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : T25Space (sp43) :=
  propLogic178 _ _ Shared00.fact33 Shared00.fact33 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : TopologyByExample.FunctionallyHausdorffSpace (sp43) :=
  propLogic178 _ _ Shared00.fact20 Shared00.fact20 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : RegularSpace (sp43) :=
  propLogic178 _ _ Shared00.fact27 Shared00.fact27 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : CompletelyRegularSpace (sp43) :=
  propLogic178 _ _ Shared00.fact13 Shared00.fact13 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : NormalSpace (sp43) :=
  propLogic178 _ _ Shared00.fact11 Shared00.fact11 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : CompletelyNormalSpace (sp43) :=
  propLogic178 _ _ Shared00.fact10 Shared00.fact10 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : PerfectlyNormalSpace (sp43) :=
  propLogic178 _ _ Shared00.fact9 Shared00.fact9 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(PreconnectedSpace (sp43)) :=
  have _h2150 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  have _h2151 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ¬(TopologyByExample.PathPreconnectedSpace (sp43)) :=
  have _h2154 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  have _h2155 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic0 _ _ fact1065 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : LocallyConnectedSpace (sp43) :=
  propLogic178 _ _ Shared00.fact23 Shared00.fact23 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic179 _ _ Shared00.fact24 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic179 _ _ Shared00.fact26 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic0 _ _ fact1064 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic8 _ _ _ fact1067 fact1065 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  have _h2170 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  have _h2171 : Nonempty TopologyByExample.BingHBernsteinSpace := condition442
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : TopologyByExample.TotallyPathDisconnectedSpace (sp43) :=
  propLogic178 _ _ Shared00.fact0 Shared00.fact0 («conditional_rule.sum-totally-path-disconnected»
    (X := (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : ¬(TotallyDisconnectedSpace (sp43)) :=
  propLogic179 _ _ Shared00.fact28 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic179 _ _ Shared00.fact32 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic179 _ _ Shared00.fact34 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic179 _ _ Shared00.fact29 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(DiscreteTopology (sp43)) :=
  propLogic179 _ _ Shared00.fact3 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic179 _ _ Shared00.fact2 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic179 _ _ Shared00.fact8 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic178 _ _ Shared00.fact16 Shared00.fact16 («conditional_rule.sum-countably-metacompact» (X
    := (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : ¬(CompactSpace (sp43)) :=
  propLogic179 _ _ Shared00.fact7 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : ¬(ParacompactSpace (sp43)) :=
  propLogic179 _ _ Shared00.fact1 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y := (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : T0Space (sp37) :=
  propLogic151 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact202 Shared00.fact19
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : T1Space (sp37) :=
  propLogic151 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact183 Shared00.fact18
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(T2Space (sp37)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(T25Space (sp37)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic156 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : ¬(RegularSpace (sp37)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic156 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(NormalSpace (sp37)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic156 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : PreconnectedSpace (sp37) :=
  propLogic152 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact189 Shared00.fact14
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact5
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic155 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact6
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : LocallyConnectedSpace (sp37) :=
  propLogic151 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact199 Shared00.fact23
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact24
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact26
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  have _h2228 : Nontrivial TopologyByExample.BingHBernsteinSpace := condition370
  propLogic69 _ _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact189 Shared00.fact14
    Shared02.fact196 («conditional_rule.wedge-not-biconnected-left» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.BingHBernsteinSpace)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard01
