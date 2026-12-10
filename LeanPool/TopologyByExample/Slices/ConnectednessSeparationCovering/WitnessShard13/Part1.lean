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

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard13

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterRudinBouquet) (TopologyByExample.RefinedErdosInfinity)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RealsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := (TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := (TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := (TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper
    (Icc (0 : ℝ) 1))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := (TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    (Icc (0 : ℝ) 1))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := (TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := (Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := (TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := (TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := (ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.HewittCondensedComb) × (Topology.WithUpper
    ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := (TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := (WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := (WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := (TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := (TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := (WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := (TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := (TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := (TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := (Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := (OnePoint TopologyByExample.OpenLongRay) × (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp76 := (OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp77 := (Topology.WithUpper ℝ) ⊕ (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp78 := Topology.WithUpper (Fin 3)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T0Space (sp42) :=
  propLogic138 _ _ _ Shared01.fact931 Shared00.fact1012 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : T1Space (sp42) :=
  propLogic138 _ _ _ Shared01.fact920 Shared00.fact1011 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : T2Space (sp42) :=
  propLogic138 _ _ _ Shared01.fact919 Shared00.fact994 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : T25Space (sp42) :=
  propLogic138 _ _ _ Shared01.fact918 Shared00.fact993 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  propLogic97 _ _ _ Shared00.fact1007 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(RegularSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact905 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact911 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(NormalSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact909 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact910 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact928 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

private theorem condition10 : Nonempty TopologyByExample.RadialPlane := by
  have h22 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h22

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition11 : Nonempty TopologyByExample.RoyLattice.Space := by
  have h24 : Nonempty TopologyByExample.RoyLattice.Space := inferInstance
  exact h24

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(PreconnectedSpace (sp42)) :=
  have _h23 : Nonempty TopologyByExample.RadialPlane := condition10
  have _h25 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(TopologyByExample.PathPreconnectedSpace (sp42)) :=
  have _h28 : Nonempty TopologyByExample.RadialPlane := condition10
  have _h29 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.RadialPlane))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic0 _ _ fact13 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(LocallyConnectedSpace TopologyByExample.RoyLattice.Space) :=
  propLogic54 _ _ _ _ Shared00.fact987 Shared00.fact994 Shared00.fact996 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(LocallyConnectedSpace (sp42)) :=
  propLogic97 _ _ _ fact15 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(LocallyPathConnectedSpace TopologyByExample.RoyLattice.Space) :=
  propLogic1 _ _ fact15 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic97 _ _ _ fact17 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RoyLattice.Space) :=
  propLogic9 _ _ _ Shared00.fact987 Shared00.fact1005 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic97 _ _ _ fact19 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic0 _ _ fact12 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact933 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic12 _ _ _ fact1 fact22 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  have _h52 : Nonempty TopologyByExample.RadialPlane := condition10
  have _h53 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact932 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact934 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact935 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact929 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(DiscreteTopology (sp42)) :=
  propLogic100 _ _ _ Shared01.fact915 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact906 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact907 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : ¬(TopologyByExample.CountablyMetacompactSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : ¬(CompactSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact903 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : ¬(ParacompactSpace (sp42)) :=
  propLogic100 _ _ _ Shared01.fact927 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : T0Space (sp44) :=
  propLogic138 _ _ _ Shared03.fact998 Shared00.fact976 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : T1Space (sp44) :=
  propLogic138 _ _ _ Shared03.fact993 Shared00.fact975 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : T2Space (sp44) :=
  propLogic138 _ _ _ Shared03.fact954 Shared00.fact967 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : T25Space (sp44) :=
  propLogic138 _ _ _ Shared03.fact1002 Shared00.fact985 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : TopologyByExample.FunctionallyHausdorffSpace (sp44) :=
  propLogic138 _ _ _ Shared03.fact978 Shared00.fact977
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : RegularSpace (sp44) :=
  propLogic138 _ _ _ Shared03.fact991 Shared00.fact983 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact973 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(NormalSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact970 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact971 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact964 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

private theorem condition45 : Nonempty TopologyByExample.Mysior := by
  have h96 : Nonempty TopologyByExample.Mysior := ⟨TopologyByExample.Mysior.infty⟩
  exact h96

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition46 : Nonempty TopologyByExample.RealsContinuumPower := by
  have h98 : Nonempty TopologyByExample.RealsContinuumPower := inferInstance
  exact h98

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(PreconnectedSpace (sp44)) :=
  have _h97 : Nonempty TopologyByExample.Mysior := condition45
  have _h99 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(TopologyByExample.PathPreconnectedSpace (sp44)) :=
  have _h102 : Nonempty TopologyByExample.Mysior := condition45
  have _h103 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(TopologyByExample.ArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact48 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(LocallyConnectedSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact982 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(LocallyPathConnectedSpace (sp44)) :=
  propLogic100 _ _ _ Shared00.fact703 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic100 _ _ _ Shared00.fact701 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic0 _ _ fact47 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RealsContinuumPower) :=
  propLogic10 _ _ _ Shared00.fact980 Shared00.fact974 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic97 _ _ _ fact54 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic12 _ _ _ fact36 fact55 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  have _h122 : Nonempty TopologyByExample.Mysior := condition45
  have _h123 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(TotallyDisconnectedSpace TopologyByExample.RealsContinuumPower) :=
  propLogic9 _ _ _ Shared00.fact971 Shared00.fact974 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic97 _ _ _ fact58 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(TotallySeparatedSpace TopologyByExample.RealsContinuumPower) :=
  propLogic1 _ _ fact58 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic97 _ _ _ fact60 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : ¬(ZeroDimensionalSpace (sp44)) :=
  propLogic100 _ _ _ Shared00.fact715 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

private theorem fact63 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.RealsContinuumPower) :=
    TopologyByExample.RealsContinuumPower.not_pseudocompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RealsContinuumPower) :=
  propLogic1 _ _ fact63 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.RealsContinuumPower)
    :=
  propLogic11 _ _ _ Shared00.fact968 fact64 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  propLogic97 _ _ _ fact65 («conditional_rule.sum-scattered» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : ¬(DiscreteTopology (sp44)) :=
  propLogic100 _ _ _ Shared03.fact981 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic100 _ _ _ Shared00.fact687 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic100 _ _ _ Shared00.fact688 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(TopologyByExample.CountablyMetacompactSpace (sp44)) :=
  propLogic97 _ _ _ Shared00.fact972 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : ¬(CompactSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact961 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(ParacompactSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact987 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : T0Space (sp70) :=
  propLogic137 _ _ _ Shared03.fact1152 Shared01.fact957 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(T1Space (sp70)) :=
  propLogic93 _ _ _ Shared01.fact958 («conditional_rule.sum-t1» (X := (TopologyByExample.OmegaOne))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(T2Space (Topology.WithUpper ℝ)) :=
  propLogic9 _ _ _ Shared01.fact947 Shared01.fact956 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : ¬(T2Space (sp70)) :=
  propLogic93 _ _ _ fact75 («conditional_rule.sum-t2» (X := (TopologyByExample.OmegaOne)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : ¬(T25Space (Topology.WithUpper ℝ)) :=
  propLogic1 _ _ fact75 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(T25Space (sp70)) :=
  propLogic93 _ _ _ fact77 («conditional_rule.sum-urysohn» (X := (TopologyByExample.OmegaOne)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(TopologyByExample.FunctionallyHausdorffSpace (Topology.WithUpper ℝ)) :=
  propLogic12 _ _ _ Shared01.fact955 Shared01.fact956 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp70)) :=
  propLogic93 _ _ _ fact79 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : SecondCountableTopology (Topology.WithUpper ℝ) :=
  have h173 : ∃ f : ℝ → ℝ, StrictMono f := ⟨id, strictMono_id⟩
  (by
    let X := ℝ
    let h_embeds_in_reals := h173
    exact (TopologyByExample.RightOrderTopologies.secondCountableTopology h_embeds_in_reals))

private theorem fact82 : TopologyByExample.SigmaLocallyFiniteBase (Topology.WithUpper ℝ) :=
  propLogic4 _ _ fact81 (fun _ ↦
    «conditional_rule.second-countable-implies-sigma-locally-finite-base» (X := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(RegularSpace (Topology.WithUpper ℝ)) :=
  propLogic39 _ _ _ fact82 Shared01.fact945 (fun _ _ ↦
    «conditional_rule.regular-sigma-locally-finite-base-implies-countably-paracompact» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(RegularSpace (sp70)) :=
  propLogic93 _ _ _ fact83 («conditional_rule.sum-regular» (X := (TopologyByExample.OmegaOne)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(CompletelyRegularSpace (Topology.WithUpper ℝ)) :=
  propLogic0 _ _ fact83 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(CompletelyRegularSpace (sp70)) :=
  propLogic93 _ _ _ fact85 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : NormalSpace (sp70) :=
  propLogic137 _ _ _ Shared03.fact1157 Shared01.fact953 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : CompletelyNormalSpace (sp70) :=
  propLogic137 _ _ _ Shared03.fact1156 Shared01.fact941 («conditional_rule.sum-completely-normal»
    (X := (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(PerfectlyNormalSpace (sp70)) :=
  propLogic68 _ _ _ Shared03.fact1136 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition90 : Nonempty TopologyByExample.OmegaOne := by
  have h188 : Nonempty TopologyByExample.OmegaOne := inferInstance
  exact h188

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition91 : Nonempty (Topology.WithUpper ℝ) := by
  have h191 : Nontrivial ℝ := inferInstance
  let : Nontrivial ℝ := h191
  have h192 : Nonempty ℝ := (by
    let X := ℝ
    let h_nontrivial := h191
    exact (inferInstance))
  let : Nonempty ℝ := h192
  have h190 : Nonempty (Topology.WithUpper ℝ) := (by
    let X := ℝ
    let h_nontrivial := h191
    let h_nonempty := h192
    exact (inferInstance))
  exact h190

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(PreconnectedSpace (sp70)) :=
  have _h189 : Nonempty TopologyByExample.OmegaOne := condition90
  have _h193 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(TopologyByExample.PathPreconnectedSpace (sp70)) :=
  have _h196 : Nonempty TopologyByExample.OmegaOne := condition90
  have _h197 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.OmegaOne)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact93 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(LocallyConnectedSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : ¬(LocallyPathConnectedSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact561 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic0 _ _ fact92 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic1 _ _ fact98 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : ¬(TopologyByExample.StronglyConnectedSpace (sp70)) :=
  have _h212 : Nonempty TopologyByExample.OmegaOne := condition90
  have _h213 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.OmegaOne))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  propLogic93 _ _ _ Shared01.fact959 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(TotallyDisconnectedSpace (Topology.WithUpper ℝ)) :=
  propLogic0 _ _ Shared01.fact959 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(TotallyDisconnectedSpace (sp70)) :=
  propLogic93 _ _ _ fact102 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : ¬(TotallySeparatedSpace (Topology.WithUpper ℝ)) :=
  propLogic1 _ _ fact75 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(TotallySeparatedSpace (sp70)) :=
  propLogic93 _ _ _ fact104 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(PerfectlyNormalSpace (Topology.WithUpper ℝ)) :=
  propLogic1 _ _ Shared01.fact945 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : ¬(ZeroDimensionalSpace (Topology.WithUpper ℝ)) :=
  propLogic9 _ _ _ Shared01.fact952 fact106 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : ¬(ZeroDimensionalSpace (sp70)) :=
  propLogic93 _ _ _ fact107 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

private theorem fact109 : ¬(Countable (Topology.WithUpper ℝ)) :=
    TopologyByExample.CardinalitySpaceCoverage.rightOrderReals_not_countable

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(TopologyByExample.ScatteredSpace (Topology.WithUpper ℝ)) :=
  propLogic7 _ _ _ fact81 fact109 (fun _ _ ↦
    «conditional_rule.scattered-second-countable-implies-countable» (X := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  propLogic93 _ _ _ fact110 («conditional_rule.sum-scattered» (X := (TopologyByExample.OmegaOne))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(DiscreteTopology (sp70)) :=
  propLogic68 _ _ _ Shared01.fact558 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  propLogic68 _ _ _ Shared03.fact1137 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  propLogic68 _ _ _ Shared03.fact1138 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TopologyByExample.CountablyMetacompactSpace (sp70)) :=
  propLogic93 _ _ _ Shared01.fact944 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(CompactSpace (sp70)) :=
  propLogic68 _ _ _ Shared03.fact1159 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(ParacompactSpace (sp70)) :=
  propLogic68 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : TopologyByExample.HasClosedPoint TopologyByExample.RoyLattice.Space :=
  have _h249 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic3 _ _ Shared00.fact1011 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point»
    (X := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : T0Space (sp22) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact931 Shared00.fact1012
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : T1Space (sp22) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact920 Shared00.fact1011
    («conditional_rule.wedge-t1» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : T2Space (sp22) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact919 Shared00.fact994
    («conditional_rule.wedge-t2» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : T25Space (sp22) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact918 Shared00.fact993
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic71 _ _ _ _ _ Shared01.fact922 fact118 Shared00.fact1007
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(RegularSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact905 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact911
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : ¬(NormalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact909 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact910
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact928
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : PreconnectedSpace (sp22) :=
  propLogic70 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact912 Shared00.fact1002
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.RoyLattice.Space) :=
  propLogic12 _ _ _ Shared00.fact988 Shared00.fact996 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RoyLattice.Space) :=
  propLogic7 _ _ _ Shared00.fact994 fact130 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(TopologyByExample.PathPreconnectedSpace (sp22)) :=
  propLogic74 _ _ _ _ _ Shared01.fact922 fact118 fact131 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(TopologyByExample.ArcConnectedSpace (sp22)) :=
  propLogic71 _ _ _ _ _ Shared01.fact922 fact118 fact130 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(LocallyConnectedSpace (sp22)) :=
  propLogic74 _ _ _ _ _ Shared01.fact922 fact118 fact15 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic74 _ _ _ _ _ Shared01.fact922 fact118 fact17
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic74 _ _ _ _ _ Shared01.fact922 fact118 fact19
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition137 : Nontrivial TopologyByExample.RoyLattice.Space := by
  have h287 : Nontrivial TopologyByExample.RoyLattice.Space := inferInstance
  exact h287

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  have _h288 : Nontrivial TopologyByExample.RoyLattice.Space := condition137
  propLogic69 _ _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact912 Shared00.fact1002
    Shared01.fact923 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact138 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact899
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact933
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RadialPlane)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact932
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact934
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact935
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact929
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(DiscreteTopology (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact915
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact907
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(TopologyByExample.CountablyMetacompactSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(CompactSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact903
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(ParacompactSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact118 Shared01.fact927
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(T0Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact411
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(T1Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact414
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(T2Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact397
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(T25Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact398
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact399
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(RegularSpace (sp6)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic111 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : NormalSpace (sp6) :=
  propLogic113 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared02.fact544 Shared01.fact404
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact386
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact383
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : PreconnectedSpace (sp6) :=
  propLogic109 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared02.fact530 Shared01.fact391
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : TopologyByExample.PathPreconnectedSpace (sp6) :=
  propLogic113 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared02.fact529 Shared01.fact408
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic111 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(LocallyConnectedSpace (sp6)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact396
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic196 _ _ _ fact152 fact160 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp6)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : ¬(TopologyByExample.UltraconnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact418
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic141 _ _ _ _ fact163 fact166 fact169 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp6)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact413
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact415
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact416
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact417
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact393
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact412
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(DiscreteTopology (sp6)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact394
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact384
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact385
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(TopologyByExample.CountablyMetacompactSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact392
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(CompactSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact380
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(ParacompactSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 Shared01.fact400 Shared01.fact407
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : T0Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact538 Shared01.fact990
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(T1Space (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact548
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(T2Space (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact550
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(T25Space (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(RegularSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : NormalSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact544 Shared01.fact387
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : PreconnectedSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact530 Shared01.fact370
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact529 Shared01.fact372
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(TopologyByExample.ArcConnectedSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(LocallyConnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact542
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition199 : Nontrivial TopologyByExample.RudinArcSpace := by
  have h411 : Nontrivial TopologyByExample.RudinArcSpace := inferInstance
  exact h411

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h412 : Nontrivial TopologyByExample.RudinArcSpace := condition199
  propLogic69 _ _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact530 Shared01.fact370
    Shared02.fact540 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact200 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared01.fact997
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact551
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact553
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact555
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact547
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(DiscreteTopology (sp24)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact535
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact543
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared02.fact523
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(TopologyByExample.CountablyMetacompactSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : ¬(CompactSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(ParacompactSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact369 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RudinArcSpace)))

private theorem fact214 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : CompactSpace (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  have h447 : ∃ x : (Icc (0 : ℝ) 1), IsBot x := ⟨⊥, isBot_bot⟩
  (by
    let X := Icc (0 : ℝ) 1
    let h_has_bot := h447
    exact (TopologyByExample.RightOrderTopologies.compactSpace h_has_bot))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : T0Space (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  (by
    let X := Icc (0 : ℝ) 1
    exact (inferInstance))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition217 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := by
  have h450 : ∃ x : (Icc (0 : ℝ) 1), IsBot x := ⟨⊥, isBot_bot⟩
  have h451 : Nonempty (Icc (0 : ℝ) 1) := (by
    let X := Icc (0 : ℝ) 1
    let h_has_bot := h450
    exact (⟨h_has_bot.choose⟩))
  let : Nonempty (Icc (0 : ℝ) 1) := h451
  have h449 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := (by
    let X := Icc (0 : ℝ) 1
    let h_has_bot := h450
    let h_nonempty := h451
    exact (inferInstance))
  exact h449

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : TopologyByExample.HasClosedPoint (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  have _h452 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic6 _ _ _ fact215 fact216 (fun _ _ ↦
    «conditional_rule.compact-t0-nonempty-implies-has-closed-point» (X := (Topology.WithUpper (Icc
    (0 : ℝ) 1))))

private theorem fact219 : TopologyByExample.HasClosedPoint ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic49 _ _ _ Shared02.fact539 fact218 (fun _ _ ↦ «conditional_rule.product-has-closed-point»
    (X := (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic47 _ _ fact219 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(T0Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact220 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))

private theorem fact222 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic1 _ _ fact220 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : ¬(T1Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact222 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : WeaklyLocallyCompactSpace (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  (by
    let X := Icc (0 : ℝ) 1
    exact (TopologyByExample.RightOrderTopologies.weaklyLocallyCompactSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : WeaklyLocallyCompactSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic49 _ _ _ Shared02.fact549 fact224 (fun _ _ ↦
    «conditional_rule.product-weakly-locally-compact.forward» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))) :=
  propLogic81 _ _ _ fact219 fact225
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition227 : Nonempty TopologyByExample.IntegerBroom := by
  have h470 : Nonempty TopologyByExample.IntegerBroom := inferInstance
  exact h470

private theorem fact228 : ¬(RegularSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1)))) :=
  have _h471 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h472 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic68 _ _ _ Shared02.fact526 («conditional_rule.product-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : ¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic84 _ _ _ fact219 fact228 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic39 _ _ _ fact226 fact229 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(T2Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact230 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))

private theorem fact232 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic1 _ _ fact230 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(T25Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact232 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))

private theorem fact234 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) :=
  propLogic0 _ _ fact232 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact214 fact234
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(RegularSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact229 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(CompletelyRegularSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper (Icc (0 : ℝ) 1)))) :=
  have _h490 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h491 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic68 _ _ _ Shared02.fact527 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic120 _ _ _ fact219 fact237 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact214 fact238
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : TopologyByExample.HereditarilyConnectedSpace (Topology.WithUpper (Icc (0
    : ℝ) 1)) :=
  (by
    let X := Icc (0 : ℝ) 1
    exact (TopologyByExample.RightOrderTopologies.hereditarilyConnectedSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : TopologyByExample.UltraconnectedSpace (Topology.WithUpper (Icc (0 : ℝ)
    1)) :=
  propLogic4 _ _ fact240 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-ultraconnected»
    (X := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : TopologyByExample.UltraconnectedSpace ((TopologyByExample.IntegerBroom)
    × (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic49 _ _ _ Shared02.fact528 fact241 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

private theorem fact243 : NormalSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc
    (0 : ℝ) 1))) :=
  propLogic3 _ _ fact242 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

private theorem fact244 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))) :=
  propLogic81 _ _ _ fact219 fact243 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : NormalSpace (sp3) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact214 Shared01.fact387 fact244
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(CompletelyNormalSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper (Icc (0 : ℝ) 1)))) :=
  have _h509 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic28 _ _ Shared02.fact524 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic120 _ _ _ fact219 fact246 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact214 fact247
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : ¬(PerfectlyNormalSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper (Icc (0 : ℝ) 1)))) :=
  have _h516 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic28 _ _ Shared02.fact546 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic84 _ _ _ fact219 fact249 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact250
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : TopologyByExample.ArcConnectedSpace (Topology.WithUpper (Icc (0 : ℝ) 1))
    := TopologyByExample.RealRayArcs.arcConnectedSpace (X := Set.Icc (0 : ℝ) 1)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : TopologyByExample.PathPreconnectedSpace (Topology.WithUpper (Icc (0 : ℝ)
    1)) :=
  propLogic4 _ _ fact252 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : PreconnectedSpace (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  propLogic3 _ _ fact253 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : PreconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic49 _ _ _ Shared02.fact530 fact254 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

private theorem fact256 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))) :=
  propLogic61 _ _ _ fact219 fact255 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : PreconnectedSpace (sp3) :=
  propLogic109 _ _ _ _ _ Shared01.fact369 fact214 Shared01.fact370 fact256
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic49 _ _ _ Shared02.fact529 fact253 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1)))) :=
  propLogic81 _ _ _ fact219 fact258 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact214 Shared01.fact372 fact259
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : TopologyByExample.LocallyArcConnectedSpace (Topology.WithUpper (Icc (0 :
    ℝ) 1)) := TopologyByExample.RealRayArcs.locallyArcConnectedSpace (X := Set.Icc (0 : ℝ) 1)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : LocallyPathConnectedSpace (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  propLogic4 _ _ fact261 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : ¬(TopologyByExample.ScatteredSpace (Topology.WithUpper (Icc (0 : ℝ) 1)))
    :=
  have h544 : ¬WellFoundedGT (Icc (0 : ℝ) 1) :=
    TopologyByExample.RightOrderSourceRepresentatives.interval_not_wellFoundedGT ℝ
  (by
    let X := Icc (0 : ℝ) 1
    let h_not_reverse_well_ordered := h544
    exact (TopologyByExample.RightOrderTopologies.not_scatteredSpace h_not_reverse_well_ordered))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : ¬(DiscreteTopology (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic0 _ _ fact263 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (Topology.WithUpper
    (Icc (0 : ℝ) 1))) :=
  propLogic10 _ _ _ fact262 fact264 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : TopologyByExample.ArcConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic130 _ _ _ _ Shared02.fact528 fact252 fact265
    («conditional_rule.product-ultraconnected-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1)))) :=
  propLogic61 _ _ _ fact219 fact266 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : TopologyByExample.ArcConnectedSpace (sp3) :=
  propLogic109 _ _ _ _ _ Shared01.fact369 fact214 Shared01.fact373 fact267
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper (Icc (0 : ℝ) 1)))) :=
  have _h553 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h554 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic68 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic84 _ _ _ fact219 fact269 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(LocallyConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact270
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(LocallyPathConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper (Icc (0 : ℝ) 1)))) :=
  have _h561 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h562 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic68 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic84 _ _ _ fact219 fact272
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact273
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) :=
  propLogic47 _ _ fact219 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact275
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

private theorem fact277 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) :=
  propLogic24 _ _ fact219 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

private theorem fact278 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) :=
  propLogic1 _ _ fact277 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  have _h575 : Nontrivial TopologyByExample.RudinArcSpace := condition199
  propLogic110 _ _ _ _ _ _ Shared01.fact369 fact214 Shared01.fact370 fact256 fact278
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact279 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

private theorem fact281 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) :=
  propLogic47 _ _ fact219 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact281
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

private theorem fact283 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) :=
  propLogic47 _ _ fact219 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact283
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper (Icc (0 : ℝ) 1))))))

private theorem fact285 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic0 _ _ fact283 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact285
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

private theorem fact287 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic1 _ _ fact230 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact287
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

private theorem fact289 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic47 _ _ fact219 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact289
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

private theorem fact291 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) :=
  propLogic0 _ _ fact220 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact291 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))

private theorem fact293 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) :=
  propLogic0 _ _ fact270 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : ¬(DiscreteTopology (sp3)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact214 fact293 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))

private theorem fact295 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) :=
  propLogic0 _ _ fact229 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact214 fact295 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) :=
  propLogic0 _ _ fact295 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact214 fact297
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(TopologyByExample.CountablyMetacompactSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared01.fact369 fact214 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : ¬(CompactSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared01.fact369 fact214 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(ParacompactSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared01.fact369 fact214 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))

private theorem fact302 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))) (Y := (TopologyByExample.AlexandroffSquare)))

private theorem fact303 : T0Space (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0
    : ℝ) 1)) (TopologyByExample.AlexandroffSquare)) :=
  propLogic151 _ _ _ _ _ fact218 Shared01.fact18 fact216 Shared01.fact29
    («conditional_rule.wedge-t0» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : T0Space (sp4) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact990 fact303
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

private theorem fact305 : ¬(Subsingleton (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic1 _ _ fact264 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : ¬(IndiscreteTopology (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic38 _ _ _ fact216 fact305 (fun _ _ ↦
    «conditional_rule.indiscrete-t0-implies-subsingleton» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(R0Space (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic7 _ _ _ fact241 fact306 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(T1Space (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic1 _ _ fact307 (fun _ ↦ «conditional_rule.t1-implies-r0» (X := (Topology.WithUpper (Icc
    (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(T1Space (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))) :=
  propLogic153 _ _ _ _ _ fact218 Shared01.fact18 fact308 («conditional_rule.wedge-t1» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(T1Space (sp4)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact302 fact309 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : PreirreducibleSpace (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  propLogic4 _ _ fact240 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(T2Space (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic9 _ _ _ fact311 fact305 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X := (Topology.WithUpper (Icc (0 :
    ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(T2Space (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))) :=
  propLogic153 _ _ _ _ _ fact218 Shared01.fact18 fact312 («conditional_rule.wedge-t2» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(T2Space (sp4)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact302 fact313 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(T25Space (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic1 _ _ fact312 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : ¬(T25Space (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))) :=
  propLogic153 _ _ _ _ _ fact218 Shared01.fact18 fact315 («conditional_rule.wedge-urysohn» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : ¬(T25Space (sp4)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact302 fact316 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))))

private theorem fact318 : TopologyByExample.StronglyConnectedSpace (Topology.WithUpper (Icc (0 :
    ℝ) 1)) :=
  propLogic4 _ _ fact311 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(TopologyByExample.FunctionallyHausdorffSpace (Topology.WithUpper (Icc
    (0 : ℝ) 1))) :=
  propLogic12 _ _ _ fact318 fact305 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))) :=
  propLogic156 _ _ _ _ _ fact218 Shared01.fact18 fact319
    («conditional_rule.wedge-functionally-hausdorff» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y
    := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic192 _ _ _ _ _ Shared01.fact369 fact302 fact320
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : ¬(RegularSpace (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic9 _ _ _ fact311 fact306 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X := (Topology.WithUpper (Icc (0
    : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : ¬(RegularSpace (TopologyByExample.ClosedPointWedge (Topology.WithUpper
    (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))) :=
  propLogic153 _ _ _ _ _ fact218 Shared01.fact18 fact322 («conditional_rule.wedge-regular» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : ¬(RegularSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact302 fact323 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(CompletelyRegularSpace (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic38 _ _ _ fact216 fact319 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))) :=
  propLogic156 _ _ _ _ _ fact218 Shared01.fact18 fact325
    («conditional_rule.wedge-completely-regular» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : ¬(CompletelyRegularSpace (sp4)) :=
  propLogic192 _ _ _ _ _ Shared01.fact369 fact302 fact326
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : CompletelyNormalSpace (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  propLogic3 _ _ fact240 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : NormalSpace (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  propLogic4 _ _ fact328 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact330 : NormalSpace (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare)) :=
  propLogic151 _ _ _ _ _ fact218 Shared01.fact18 fact329 Shared01.fact23
    («conditional_rule.wedge-normal» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : NormalSpace (sp4) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact387 fact330
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(CompletelyNormalSpace (sp4)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact381
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact382
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

private theorem fact334 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare)) :=
  propLogic152 _ _ _ _ _ fact218 Shared01.fact18 fact254 Shared01.fact10
    («conditional_rule.wedge-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : PreconnectedSpace (sp4) :=
  propLogic185 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact370 fact334
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

private theorem fact336 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare)) :=
  propLogic151 _ _ _ _ _ fact218 Shared01.fact18 fact253 Shared01.fact9
    («conditional_rule.wedge-path-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact372 fact336
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

private theorem fact338 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare)) :=
  propLogic152 _ _ _ _ _ fact218 Shared01.fact18 fact252 Shared01.fact0
    («conditional_rule.wedge-arc-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : TopologyByExample.ArcConnectedSpace (sp4) :=
  propLogic185 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact373 fact338
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))) :=
  propLogic154 _ _ _ _ _ fact218 Shared01.fact18 Shared01.fact14
    («conditional_rule.wedge-locally-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(LocallyConnectedSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact302 fact340
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))) :=
  propLogic154 _ _ _ _ _ fact218 Shared01.fact18 Shared01.fact21
    («conditional_rule.wedge-locally-path-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y
    := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact302 fact342
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))) :=
  propLogic154 _ _ _ _ _ fact218 Shared01.fact18 Shared01.fact22
    («conditional_rule.wedge-locally-arc-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y
    := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact302 fact344
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))) :=
  propLogic154 _ _ _ _ _ fact218 Shared01.fact18 Shared01.fact33
    («conditional_rule.wedge-ultraconnected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))) :=
  propLogic141 _ _ _ _ fact336 fact342 fact346 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  have _h714 : Nontrivial TopologyByExample.RudinArcSpace := condition199
  propLogic110 _ _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact370 fact334 fact347
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact348 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact997
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact999
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y
    := (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact998
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact1000
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact1002
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact995
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : ¬(DiscreteTopology (sp4)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact989
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact986
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact987
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(TopologyByExample.CountablyMetacompactSpace (sp4)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(CompactSpace (sp4)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(ParacompactSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact302 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : T0Space (sp66) :=
  propLogic137 _ _ _ Shared02.fact839 Shared01.fact957 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(T1Space (sp66)) :=
  propLogic93 _ _ _ Shared01.fact958 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(T2Space (sp66)) :=
  propLogic93 _ _ _ fact75 («conditional_rule.sum-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(T25Space (sp66)) :=
  propLogic68 _ _ _ Shared01.fact483 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact484 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(RegularSpace (sp66)) :=
  propLogic68 _ _ _ Shared02.fact807 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(CompletelyRegularSpace (sp66)) :=
  propLogic68 _ _ _ Shared02.fact808 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(NormalSpace (sp66)) :=
  propLogic68 _ _ _ Shared02.fact809 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(CompletelyNormalSpace (sp66)) :=
  propLogic68 _ _ _ Shared02.fact810 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(PerfectlyNormalSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact492 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition372 : Nonempty TopologyByExample.KirchSpace := by
  have h763 : Nonempty TopologyByExample.KirchSpace := inferInstance
  exact h763

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(PreconnectedSpace (sp66)) :=
  have _h764 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h765 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  have _h768 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h769 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KirchSpace)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact374 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : LocallyConnectedSpace (sp66) :=
  propLogic137 _ _ _ Shared02.fact826 Shared01.fact952 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(LocallyPathConnectedSpace (sp66)) :=
  propLogic68 _ _ _ Shared02.fact828 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic68 _ _ _ Shared02.fact824 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic0 _ _ fact373 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic8 _ _ _ fact376 fact374 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  have _h784 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h785 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  propLogic93 _ _ _ Shared01.fact959 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(TotallyDisconnectedSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact496 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(TotallySeparatedSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact497 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(ZeroDimensionalSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact498 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  propLogic68 _ _ _ Shared02.fact836 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(DiscreteTopology (sp66)) :=
  propLogic68 _ _ _ Shared02.fact823 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact472 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact473 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(TopologyByExample.CountablyMetacompactSpace (sp66)) :=
  propLogic93 _ _ _ Shared01.fact944 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(CompactSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact471 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : ¬(ParacompactSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact490 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(T0Space (sp35)) :=
  propLogic47 _ _ Shared00.fact979 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : ¬(T0Space (sp9)) :=
  propLogic97 _ _ _ fact393 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : ¬(T1Space (sp35)) :=
  propLogic1 _ _ fact393 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(T1Space (sp9)) :=
  propLogic97 _ _ _ fact395 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : LocallyPathConnectedSpace (sp35) :=
  propLogic45 _ _ _ Shared00.fact979 Shared00.fact980
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic47 _ _ Shared00.fact979
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : ¬(T2Space (sp35)) :=
  propLogic10 _ _ _ fact397 fact398 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : ¬(T2Space (sp9)) :=
  propLogic97 _ _ _ fact399 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : ¬(T25Space (sp35)) :=
  propLogic1 _ _ fact399 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(T25Space (sp9)) :=
  propLogic97 _ _ _ fact401 («conditional_rule.sum-urysohn» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic0 _ _ fact401 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic97 _ _ _ fact403 («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : RegularSpace (sp35) :=
  propLogic45 _ _ _ Shared00.fact979 Shared00.fact983
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : RegularSpace (sp9) :=
  propLogic138 _ _ _ Shared02.fact506 fact405 («conditional_rule.sum-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : CompletelyRegularSpace (sp35) :=
  propLogic43 _ _ _ Shared00.fact979 Shared00.fact970
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : CompletelyRegularSpace (sp9) :=
  propLogic138 _ _ _ Shared02.fact488 fact407 («conditional_rule.sum-completely-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(NormalSpace TopologyByExample.RealsContinuumPower) :=
    TopologyByExample.RealsContinuumPower.not_normalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(NormalSpace (sp35)) :=
  propLogic46 _ _ _ Shared00.fact979 fact409 («conditional_rule.indiscrete-loop-blowup-normal» (X
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(NormalSpace (sp9)) :=
  propLogic97 _ _ _ fact410 («conditional_rule.sum-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(CompletelyNormalSpace TopologyByExample.RealsContinuumPower) :=
  propLogic0 _ _ fact409 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic44 _ _ _ Shared00.fact979 fact412
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic97 _ _ _ fact413 («conditional_rule.sum-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : ¬(PerfectlyNormalSpace TopologyByExample.RealsContinuumPower) :=
  propLogic1 _ _ fact412 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic46 _ _ _ Shared00.fact979 fact415
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic97 _ _ _ fact416 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition418 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h858 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h858

private theorem condition419 : Nonempty (sp35) := by
  have h860 : Nonempty (sp35) := inferInstance
  exact h860

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(PreconnectedSpace (sp9)) :=
  have _h859 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h861 : Nonempty (sp35) := condition419
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(TopologyByExample.PathPreconnectedSpace (sp9)) :=
  have _h864 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h865 : Nonempty (sp35) := condition419
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic0 _ _ fact421 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : LocallyConnectedSpace (sp35) :=
  propLogic45 _ _ _ Shared00.fact979 Shared00.fact982
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : LocallyConnectedSpace (sp9) :=
  propLogic138 _ _ _ Shared03.fact417 fact423 («conditional_rule.sum-locally-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic97 _ _ _ fact398 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  propLogic0 _ _ fact420 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic8 _ _ _ fact424 fact421 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  have _h882 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h883 : Nonempty (sp35) := condition419
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic47 _ _ Shared00.fact979
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic97 _ _ _ fact430 («conditional_rule.sum-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic0 _ _ fact430 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic97 _ _ _ fact432 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic1 _ _ fact399 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic97 _ _ _ fact434 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic47 _ _ Shared00.fact979 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic97 _ _ _ fact436 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic0 _ _ fact393 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic97 _ _ _ fact438 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : ¬(WeaklyLocallyCompactSpace (sp35)) :=
  propLogic46 _ _ _ Shared00.fact979 Shared00.fact973
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : ¬(DiscreteTopology (sp35)) :=
  propLogic0 _ _ fact440 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(DiscreteTopology (sp9)) :=
  propLogic97 _ _ _ fact441 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic0 _ _ fact416 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic97 _ _ _ fact443 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic0 _ _ fact443 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic97 _ _ _ fact445 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(TopologyByExample.CountablyMetacompactSpace (sp35)) :=
  propLogic44 _ _ _ Shared00.fact979 Shared00.fact972
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(TopologyByExample.CountablyMetacompactSpace (sp9)) :=
  propLogic97 _ _ _ fact447 («conditional_rule.sum-countably-metacompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(CompactSpace TopologyByExample.RealsContinuumPower) :=
  propLogic0 _ _ Shared00.fact973 (fun _ ↦
    «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(CompactSpace (sp35)) :=
  propLogic44 _ _ _ Shared00.fact979 fact449 («conditional_rule.indiscrete-loop-blowup-compact» (X
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : ¬(CompactSpace (sp9)) :=
  propLogic97 _ _ _ fact450 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(ParacompactSpace TopologyByExample.RealsContinuumPower) :=
  propLogic39 _ _ _ Shared00.fact967 fact409 (fun _ _ ↦
    «conditional_rule.paracompact-t2-implies-normal» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(ParacompactSpace (sp35)) :=
  propLogic46 _ _ _ Shared00.fact979 fact452 («conditional_rule.indiscrete-loop-blowup-paracompact»
    (X := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(ParacompactSpace (sp9)) :=
  propLogic97 _ _ _ fact453 («conditional_rule.sum-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : T0Space (sp30) :=
  propLogic138 _ _ _ Shared03.fact941 Shared00.fact976 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : T1Space (sp30) :=
  propLogic138 _ _ _ Shared00.fact657 Shared00.fact975 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : T2Space (sp30) :=
  propLogic138 _ _ _ Shared01.fact890 Shared00.fact967 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : T25Space (sp30) :=
  propLogic138 _ _ _ Shared00.fact666 Shared00.fact985 («conditional_rule.sum-urysohn» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : TopologyByExample.FunctionallyHausdorffSpace (sp30) :=
  propLogic138 _ _ _ Shared00.fact636 Shared00.fact977
    («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : RegularSpace (sp30) :=
  propLogic138 _ _ _ Shared02.fact506 Shared00.fact983 («conditional_rule.sum-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : CompletelyRegularSpace (sp30) :=
  propLogic138 _ _ _ Shared02.fact488 Shared00.fact970 («conditional_rule.sum-completely-regular»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : ¬(NormalSpace (sp30)) :=
  propLogic97 _ _ _ fact409 («conditional_rule.sum-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : ¬(CompletelyNormalSpace (sp30)) :=
  propLogic97 _ _ _ fact412 («conditional_rule.sum-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : ¬(PreconnectedSpace (sp30)) :=
  have _h956 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h957 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(TopologyByExample.PathPreconnectedSpace (sp30)) :=
  have _h960 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h961 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic0 _ _ fact466 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : LocallyConnectedSpace (sp30) :=
  propLogic138 _ _ _ Shared03.fact417 Shared00.fact982 («conditional_rule.sum-locally-connected» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  propLogic0 _ _ fact465 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic12 _ _ _ fact456 fact472 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  have _h978 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h979 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(DiscreteTopology (sp30)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : ¬(TopologyByExample.CountablyMetacompactSpace (sp30)) :=
  propLogic97 _ _ _ Shared00.fact972 («conditional_rule.sum-countably-metacompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : ¬(CompactSpace (sp30)) :=
  propLogic97 _ _ _ fact449 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : ¬(ParacompactSpace (sp30)) :=
  propLogic97 _ _ _ fact452 («conditional_rule.sum-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : T0Space (sp48) :=
  propLogic138 _ _ _ Shared03.fact941 Shared01.fact957 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(T1Space (sp48)) :=
  propLogic97 _ _ _ Shared01.fact958 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(T2Space (sp48)) :=
  propLogic97 _ _ _ fact75 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : ¬(T25Space (sp48)) :=
  propLogic97 _ _ _ fact77 («conditional_rule.sum-urysohn» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic97 _ _ _ fact79 («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(RegularSpace (sp48)) :=
  propLogic97 _ _ _ fact83 («conditional_rule.sum-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : ¬(CompletelyRegularSpace (sp48)) :=
  propLogic97 _ _ _ fact85 («conditional_rule.sum-completely-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : NormalSpace (sp48) :=
  propLogic138 _ _ _ Shared03.fact468 Shared01.fact953 («conditional_rule.sum-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : CompletelyNormalSpace (sp48) :=
  propLogic138 _ _ _ Shared03.fact429 Shared01.fact941 («conditional_rule.sum-completely-normal» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : ¬(PreconnectedSpace (sp48)) :=
  have _h1022 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h1023 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(TopologyByExample.PathPreconnectedSpace (sp48)) :=
  have _h1026 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h1027 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(TopologyByExample.ArcConnectedSpace (sp48)) :=
  propLogic0 _ _ fact496 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : LocallyConnectedSpace (sp48) :=
  propLogic138 _ _ _ Shared03.fact417 Shared01.fact952 («conditional_rule.sum-locally-connected» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(LocallyPathConnectedSpace (sp48)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic0 _ _ fact495 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic8 _ _ _ fact498 fact496 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  have _h1042 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h1043 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(ZeroDimensionalSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(DiscreteTopology (sp48)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(TopologyByExample.CountablyMetacompactSpace (sp48)) :=
  propLogic97 _ _ _ Shared01.fact944 («conditional_rule.sum-countably-metacompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(CompactSpace (sp48)) :=
  propLogic97 _ _ _ Shared01.fact938 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : ¬(ParacompactSpace (sp48)) :=
  propLogic97 _ _ _ Shared01.fact954 («conditional_rule.sum-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : T0Space (sp19) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact162 Shared00.fact976
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : T1Space (sp19) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact167 Shared00.fact975
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : T2Space (sp19) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact176 Shared00.fact967
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : T25Space (sp19) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact192 Shared00.fact985
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : TopologyByExample.FunctionallyHausdorffSpace (sp19) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact163 Shared00.fact977
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : RegularSpace (sp19) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared03.fact366 Shared00.fact983
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : CompletelyRegularSpace (sp19) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared03.fact346 Shared00.fact970
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(NormalSpace (sp19)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared00.fact979 fact409 («conditional_rule.wedge-normal»
    (X := (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared00.fact979 fact412
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : PreconnectedSpace (sp19) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared03.fact351 Shared00.fact971
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(TopologyByExample.PathPreconnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : LocallyConnectedSpace (sp19) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact178 Shared00.fact982
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition531 : Nontrivial TopologyByExample.RealsContinuumPower := by
  have h1100 : Nontrivial TopologyByExample.RealsContinuumPower := inferInstance
  exact h1100

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  have _h1101 : Nontrivial TopologyByExample.RealsContinuumPower := condition531
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared03.fact351 Shared00.fact971
    Shared00.fact174 («conditional_rule.wedge-not-biconnected-left» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact532 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint TopologyByExample.LongRay))
    (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(DiscreteTopology (sp19)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(TopologyByExample.CountablyMetacompactSpace (sp19)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared00.fact979 Shared00.fact972
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(CompactSpace (sp19)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared00.fact979 fact449
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(ParacompactSpace (sp19)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared00.fact979 fact452
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : T0Space (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic151 _ _ _ _ _ Shared03.fact1083 Shared02.fact121 Shared03.fact1082 Shared02.fact122
    («conditional_rule.wedge-t0» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : T0Space (sp5) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact565 fact547
    («conditional_rule.wedge-t0» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(T1Space (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact560 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge (Topology.WithUpper
    ℕ) (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(T2Space (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact561 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge (Topology.WithUpper
    ℕ) (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(T25Space (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact572
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact573
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(RegularSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : NormalSpace (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic151 _ _ _ _ _ Shared03.fact1083 Shared02.fact121 Shared03.fact1084 Shared02.fact109
    («conditional_rule.wedge-normal» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : NormalSpace (sp5) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact578 fact555
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact557 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic152 _ _ _ _ _ Shared03.fact1083 Shared02.fact121 Shared03.fact1066 Shared02.fact106
    («conditional_rule.wedge-completely-normal» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : CompletelyNormalSpace (sp5) :=
  propLogic185 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact564 fact557
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact560 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic152 _ _ _ _ _ Shared03.fact1083 Shared02.fact121 Shared03.fact1072 Shared02.fact113
    («conditional_rule.wedge-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : PreconnectedSpace (sp5) :=
  propLogic185 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact570 fact560
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic154 _ _ _ _ _ Shared03.fact1083 Shared02.fact121 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(TopologyByExample.PathPreconnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact546 fact562 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic155 _ _ _ _ _ Shared03.fact1083 Shared02.fact121 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic192 _ _ _ _ _ Shared03.fact574 fact546 fact564 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact566 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic151 _ _ _ _ _ Shared03.fact1083 Shared02.fact121 Shared03.fact1086 Shared02.fact123
    («conditional_rule.wedge-locally-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : LocallyConnectedSpace (sp5) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact577 fact566
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic154 _ _ _ _ _ Shared03.fact1083 Shared02.fact121 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact546 fact568
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic154 _ _ _ _ _ Shared03.fact1083 Shared02.fact121 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact546 fact570
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic8 _ _ _ fact566 fact562 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem condition573 : Nontrivial TopologyByExample.MixedRay := by
  have h1184 : Nontrivial TopologyByExample.MixedRay := inferInstance
  exact h1184

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  have _h1185 : Nontrivial TopologyByExample.MixedRay := condition573
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact570 fact560 fact572
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic1 _ _ fact574 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact583
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact585
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact584
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact586
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact587
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact581
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(DiscreteTopology (sp5)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact571
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact562
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact563
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(TopologyByExample.CountablyMetacompactSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(CompactSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(ParacompactSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact546 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : T0Space (sp14) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared03.fact941 Shared01.fact82
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(T1Space (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact83
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(T2Space (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact39
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(T25Space (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact65
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact66
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : ¬(RegularSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact51
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact52
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(NormalSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact75
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact50
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact77
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : PreconnectedSpace (sp14) :=
  propLogic152 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared03.fact437 Shared01.fact54
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : TopologyByExample.PathPreconnectedSpace (sp14) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared03.fact455 Shared01.fact53
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact36
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

private theorem fact601 : LocallyPathConnectedSpace (TopologyByExample.ClosedExtension (ℝ)) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X := (ℝ)))

private theorem fact602 : LocallyConnectedSpace (TopologyByExample.ClosedExtension (ℝ)) :=
  propLogic3 _ _ fact601 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : LocallyConnectedSpace (sp14) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared03.fact417 fact602
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact70
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic62 _ _ Shared00.fact961 («conditional_rule.closed-extension-dispersion-point» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition607 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := by
  have h1252 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h1252

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  have _h1253 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition607
  propLogic69 _ _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared03.fact437 Shared01.fact54 fact606
    («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic1 _ _ fact608 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact85
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact84
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact86
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact63
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact80
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(DiscreteTopology (sp14)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact64
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact40
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact41
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : ¬(TopologyByExample.CountablyMetacompactSpace (sp14)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact61
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(CompactSpace (sp14)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact38
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : ¬(ParacompactSpace (sp14)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact69 Shared01.fact76
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

private theorem fact622 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ)) :=
  propLogic4 _ _ Shared03.fact1083 (fun _ ↦ «conditional_rule.closed-extension-has-closed-point» (X
    := (Topology.WithUpper ℕ)))

private theorem fact624 : T0Space (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) :=
  propLogic14 _ _ Shared03.fact1082 («conditional_rule.closed-extension-t0» (X :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic160 _ _ _ _ _ fact623 Shared03.fact408 fact624 Shared03.fact941
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : T0Space (sp1) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact565 fact625
    («conditional_rule.wedge-t0» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(T1Space (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact560 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : ¬(T2Space (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact561 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : ¬(T25Space (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact572
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact573
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(RegularSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(CompletelyRegularSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

private theorem fact633 : TopologyByExample.UltraconnectedSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ)) :=
  propLogic14 _ _ Shared03.fact1070 («conditional_rule.closed-extension-ultraconnected» (X :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : NormalSpace (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) :=
  propLogic3 _ _ fact633 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))))

private theorem fact635 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic160 _ _ _ _ _ fact623 Shared03.fact408 fact634 Shared03.fact468
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℕ))) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : NormalSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact578 fact635
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : TopologyByExample.HereditarilyConnectedSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) :=
  propLogic14 _ _ Shared03.fact1065 («conditional_rule.closed-extension-hereditarily-connected» (X
    := (Topology.WithUpper ℕ)))

private theorem fact638 : CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ)) :=
  propLogic3 _ _ fact637 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X :=
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic161 _ _ _ _ _ fact623 Shared03.fact408 fact638 Shared03.fact429
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : CompletelyNormalSpace (sp1) :=
  propLogic185 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact564 fact639
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X := (Topology.WithUpper ℕ)))

private theorem fact643 : PreconnectedSpace (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℕ)) :=
  propLogic3 _ _ fact642 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))))

private theorem fact644 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic161 _ _ _ _ _ fact623 Shared03.fact408 fact643 Shared03.fact437
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : PreconnectedSpace (sp1) :=
  propLogic185 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact570 fact644
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

private theorem fact646 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay)) :=
  propLogic160 _ _ _ _ _ fact623 Shared03.fact408 fact642 Shared03.fact455
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact569 fact646
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition648 : Nonempty (Topology.WithUpper ℕ) := by
  have h1337 : ∃ x : ℕ, IsBot x := ⟨⊥, isBot_bot⟩
  have h1338 : Nonempty ℕ := (by
    let X := ℕ
    let h_has_bot := h1337
    exact (⟨h_has_bot.choose⟩))
  let : Nonempty ℕ := h1338
  have h1336 : Nonempty (Topology.WithUpper ℕ) := (by
    let X := ℕ
    let h_has_bot := h1337
    let h_nonempty := h1338
    exact (inferInstance))
  exact h1336

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) :=
  have _h1339 : Nonempty (Topology.WithUpper ℕ) := condition648
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X := (Topology.WithUpper
    ℕ)))

private theorem fact650 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic164 _ _ _ _ _ fact623 Shared03.fact408 fact649 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(TopologyByExample.ArcConnectedSpace (sp1)) :=
  propLogic192 _ _ _ _ _ Shared03.fact574 fact622 fact650 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))))

private theorem fact652 : LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ)) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : LocallyConnectedSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ)) :=
  propLogic3 _ _ fact652 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))))

private theorem fact654 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic160 _ _ _ _ _ fact623 Shared03.fact408 fact653 Shared03.fact417
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : LocallyConnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact577 fact654
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic163 _ _ _ _ _ fact623 Shared03.fact408 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact622 fact656
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

private theorem fact658 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))) :=
  have _h1358 : Nonempty (Topology.WithUpper ℕ) := condition648
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic162 _ _ _ _ _ fact623 Shared03.fact408 fact658
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact622 fact659
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : ¬(TotallyDisconnectedSpace (Topology.WithUpper ℕ)) :=
  propLogic0 _ _ Shared03.fact1093 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (Topology.WithUpper ℕ)))

private theorem fact662 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))) :=
  propLogic62 _ _ fact661 («conditional_rule.closed-extension-dispersion-point» (X :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))) :=
  have _h1369 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition607
  propLogic110 _ _ _ _ _ _ fact623 Shared03.fact408 fact643 Shared03.fact437 fact662
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (OnePoint TopologyByExample.OpenLongRay)))

private theorem fact664 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic1 _ _ fact663 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  have _h1372 : Nontrivial TopologyByExample.MixedRay := condition573
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact570 fact644 fact664
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact665 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact583
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact585
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact584
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact586
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact587
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact581
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : ¬(DiscreteTopology (sp1)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact571
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact562
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact563
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(TopologyByExample.CountablyMetacompactSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(CompactSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(ParacompactSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact622 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : ¬(T0Space (sp52)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(T1Space (sp52)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(T2Space (sp52)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(T25Space (sp52)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp52)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : RegularSpace (sp52) :=
  propLogic137 _ _ _ Shared03.fact704 Shared00.fact983 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : CompletelyRegularSpace (sp52) :=
  propLogic137 _ _ _ Shared03.fact681 Shared00.fact970 («conditional_rule.sum-completely-regular»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(NormalSpace (sp52)) :=
  propLogic93 _ _ _ fact409 («conditional_rule.sum-normal» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(CompletelyNormalSpace (sp52)) :=
  propLogic93 _ _ _ fact412 («conditional_rule.sum-completely-normal» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic93 _ _ _ fact415 («conditional_rule.sum-perfectly-normal» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition689 : Nonempty (WithTopology Bool ⊤) := by
  have h1422 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h1422
  have h1421 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h1422
    exact (inferInstance))
  exact h1421

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(PreconnectedSpace (sp52)) :=
  have _h1423 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h1424 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : ¬(TopologyByExample.PathPreconnectedSpace (sp52)) :=
  have _h1427 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h1428 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(TopologyByExample.ArcConnectedSpace (sp52)) :=
  propLogic0 _ _ fact691 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : LocallyConnectedSpace (sp52) :=
  propLogic137 _ _ _ Shared03.fact631 Shared00.fact982 («conditional_rule.sum-locally-connected» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : LocallyPathConnectedSpace (sp52) :=
  propLogic137 _ _ _ Shared03.fact630 Shared00.fact980
    («conditional_rule.sum-locally-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic0 _ _ fact690 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic8 _ _ _ fact693 fact691 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  have _h1443 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h1444 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(ZeroDimensionalSpace TopologyByExample.RealsContinuumPower) :=
  propLogic9 _ _ _ Shared00.fact982 fact452 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-paracompact» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(ZeroDimensionalSpace (sp52)) :=
  propLogic93 _ _ _ fact702 («conditional_rule.sum-zero-dimensional» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(DiscreteTopology (sp52)) :=
  propLogic68 _ _ _ Shared03.fact656 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(TopologyByExample.CountablyMetacompactSpace (sp52)) :=
  propLogic93 _ _ _ Shared00.fact972 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(CompactSpace (sp52)) :=
  propLogic93 _ _ _ fact449 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(ParacompactSpace (sp52)) :=
  propLogic93 _ _ _ fact452 («conditional_rule.sum-paracompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : T0Space (sp58) :=
  propLogic137 _ _ _ Shared03.fact1029 Shared01.fact957 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(T1Space (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1041 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : ¬(T2Space (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1042 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(T25Space (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1046 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1028 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : ¬(RegularSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(CompletelyRegularSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : NormalSpace (sp58) :=
  propLogic137 _ _ _ Shared03.fact1037 Shared01.fact953 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(CompletelyNormalSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : ¬(PerfectlyNormalSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1013 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition721 : Nonempty TopologyByExample.PosetTwoZeros := by
  have h1491 : Nonempty TopologyByExample.PosetTwoZeros := inferInstance
  exact h1491

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(PreconnectedSpace (sp58)) :=
  have _h1492 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h1493 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : ¬(TopologyByExample.PathPreconnectedSpace (sp58)) :=
  have _h1496 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h1497 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.PosetTwoZeros))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact723 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : LocallyConnectedSpace (sp58) :=
  propLogic137 _ _ _ Shared03.fact1035 Shared01.fact952 («conditional_rule.sum-locally-connected»
    (X := (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : LocallyPathConnectedSpace (sp58) :=
  propLogic137 _ _ _ Shared03.fact1036 Shared01.fact951
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1034 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic0 _ _ fact722 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic8 _ _ _ fact725 fact723 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  have _h1512 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h1513 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1044 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : ¬(TotallyDisconnectedSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1043 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : ¬(TotallySeparatedSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1045 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(ZeroDimensionalSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1048 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic93 _ _ _ fact110 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : ¬(DiscreteTopology (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1027 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1014 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact1015 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologyByExample.CountablyMetacompactSpace (sp58)) :=
  propLogic93 _ _ _ Shared01.fact944 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(CompactSpace (sp58)) :=
  propLogic93 _ _ _ Shared01.fact938 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : ¬(ParacompactSpace (sp58)) :=
  propLogic93 _ _ _ Shared01.fact954 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : ¬(T0Space (sp61)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : ¬(T1Space (sp61)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : ¬(T2Space (sp61)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : ¬(T25Space (sp61)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : RegularSpace (sp61) :=
  propLogic137 _ _ _ Shared03.fact704 Shared01.fact409 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : CompletelyRegularSpace (sp61) :=
  propLogic137 _ _ _ Shared03.fact681 Shared01.fact389 («conditional_rule.sum-completely-regular»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : NormalSpace (sp61) :=
  propLogic137 _ _ _ Shared03.fact696 Shared01.fact387 («conditional_rule.sum-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(CompletelyNormalSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact381 («conditional_rule.sum-completely-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(PerfectlyNormalSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact382 («conditional_rule.sum-perfectly-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition752 : Nonempty TopologyByExample.RudinArcSpace := by
  have h1559 : Nonempty TopologyByExample.RudinArcSpace := inferInstance
  exact h1559

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(PreconnectedSpace (sp61)) :=
  have _h1558 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h1560 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  have _h1563 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h1564 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact754 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : LocallyConnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared03.fact631 Shared01.fact402 («conditional_rule.sum-locally-connected» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : LocallyPathConnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared03.fact630 Shared01.fact371
    («conditional_rule.sum-locally-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic0 _ _ fact753 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic8 _ _ _ fact756 fact754 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  have _h1579 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h1580 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TotallyDisconnectedSpace (sp61)) :=
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(TotallySeparatedSpace (sp61)) :=
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(ZeroDimensionalSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact1002 («conditional_rule.sum-zero-dimensional» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(DiscreteTopology (sp61)) :=
  propLogic68 _ _ _ Shared03.fact656 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(TopologyByExample.CountablyMetacompactSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact376 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(CompactSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact379 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : ¬(ParacompactSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact406 («conditional_rule.sum-paracompact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : T0Space (sp77) :=
  propLogic137 _ _ _ Shared01.fact957 Shared01.fact1003 («conditional_rule.sum-t0» (X :=
    (Topology.WithUpper ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : ¬(T1Space (sp77)) :=
  propLogic68 _ _ _ Shared01.fact958 («conditional_rule.sum-t1» (X := (Topology.WithUpper ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : ¬(T2Space (sp77)) :=
  propLogic68 _ _ _ fact75 («conditional_rule.sum-t2» (X := (Topology.WithUpper ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : ¬(T25Space (sp77)) :=
  propLogic68 _ _ _ fact77 («conditional_rule.sum-urysohn» (X := (Topology.WithUpper ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp77)) :=
  propLogic68 _ _ _ fact79 («conditional_rule.sum-functionally-hausdorff» (X := (Topology.WithUpper
    ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : ¬(RegularSpace (sp77)) :=
  propLogic68 _ _ _ fact83 («conditional_rule.sum-regular» (X := (Topology.WithUpper ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(CompletelyRegularSpace (sp77)) :=
  propLogic68 _ _ _ fact85 («conditional_rule.sum-completely-regular» (X := (Topology.WithUpper ℝ))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : NormalSpace (sp77) :=
  propLogic137 _ _ _ Shared01.fact953 Shared01.fact1021 («conditional_rule.sum-normal» (X :=
    (Topology.WithUpper ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : CompletelyNormalSpace (sp77) :=
  propLogic137 _ _ _ Shared01.fact941 Shared01.fact1015 («conditional_rule.sum-completely-normal»
    (X := (Topology.WithUpper ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : ¬(PerfectlyNormalSpace (sp77)) :=
  propLogic68 _ _ _ fact106 («conditional_rule.sum-perfectly-normal» (X := (Topology.WithUpper ℝ))
    (Y := (Prop)))

private theorem condition783 : Nonempty Prop := by
  have h1626 : Nonempty Prop := inferInstance
  exact h1626

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(PreconnectedSpace (sp77)) :=
  have _h1625 : Nonempty (Topology.WithUpper ℝ) := condition91
  have _h1627 : Nonempty Prop := condition783
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Topology.WithUpper ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ¬(TopologyByExample.PathPreconnectedSpace (sp77)) :=
  have _h1630 : Nonempty (Topology.WithUpper ℝ) := condition91
  have _h1631 : Nonempty Prop := condition783
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Topology.WithUpper ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : ¬(TopologyByExample.ArcConnectedSpace (sp77)) :=
  propLogic0 _ _ fact785 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : LocallyConnectedSpace (sp77) :=
  propLogic137 _ _ _ Shared01.fact952 Shared01.fact1024 («conditional_rule.sum-locally-connected»
    (X := (Topology.WithUpper ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : LocallyPathConnectedSpace (sp77) :=
  propLogic137 _ _ _ Shared01.fact951 Shared01.fact1023
    («conditional_rule.sum-locally-path-connected» (X := (Topology.WithUpper ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp77)) :=
  propLogic93 _ _ _ Shared01.fact1031 («conditional_rule.sum-locally-arc-connected» (X :=
    (Topology.WithUpper ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(TopologyByExample.BiconnectedSpace (sp77)) :=
  propLogic0 _ _ fact784 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : ¬(TopologyByExample.HasDispersionPoint (sp77)) :=
  propLogic8 _ _ _ fact787 fact785 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(TopologyByExample.StronglyConnectedSpace (sp77)) :=
  have _h1646 : Nonempty (Topology.WithUpper ℝ) := condition91
  have _h1647 : Nonempty Prop := condition783
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Topology.WithUpper ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp77)) :=
  propLogic68 _ _ _ Shared01.fact959 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Topology.WithUpper ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(TotallyDisconnectedSpace (sp77)) :=
  propLogic68 _ _ _ fact102 («conditional_rule.sum-totally-disconnected» (X := (Topology.WithUpper
    ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : ¬(TotallySeparatedSpace (sp77)) :=
  propLogic68 _ _ _ fact104 («conditional_rule.sum-totally-separated» (X := (Topology.WithUpper ℝ))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(ZeroDimensionalSpace (sp77)) :=
  propLogic68 _ _ _ fact107 («conditional_rule.sum-zero-dimensional» (X := (Topology.WithUpper ℝ))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(TopologyByExample.ScatteredSpace (sp77)) :=
  propLogic68 _ _ _ fact110 («conditional_rule.sum-scattered» (X := (Topology.WithUpper ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(DiscreteTopology (sp77)) :=
  propLogic68 _ _ _ Shared01.fact946 («conditional_rule.sum-discrete» (X := (Topology.WithUpper ℝ))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(TopologicalSpace.MetrizableSpace (Topology.WithUpper ℝ)) :=
  propLogic0 _ _ fact75 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : ¬(TopologicalSpace.MetrizableSpace (sp77)) :=
  propLogic68 _ _ _ fact799 («conditional_rule.sum-metrizable» (X := (Topology.WithUpper ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(¬ IsMeagre (Set.univ : Set (Topology.WithUpper ℝ))) :=
  have h1669 : NoMaxOrder ℝ := inferInstance
  let : NoMaxOrder ℝ := h1669
  have h1670 : ∃ f : ℝ → ℝ, StrictMono f := ⟨id, strictMono_id⟩
  have h1671 : ∃ s : Set ℝ, s.Countable ∧ ∀ x, ∃ y ∈ s, x ≤ y := (by
    let X := ℝ
    let h_no_top := h1669
    let h_embeds_in_reals := h1670
    exact TopologyByExample.RightOrderTopologies.countableCofinal_of_embeds h_embeds_in_reals)
  (by
    let X := ℝ
    let h_no_top := h1669
    let h_embeds_in_reals := h1670
    let h_countable_cofinal := h1671
    exact (TopologyByExample.RightOrderTopologies.not_not_isMeagre_univ h_countable_cofinal))

private theorem fact802 : ¬(BaireSpace (Topology.WithUpper ℝ)) :=
  have _h1672 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic0 _ _ fact801 (fun _ ↦ «conditional_rule.baire-nonempty-implies-second-category» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (Topology.WithUpper ℝ)) :=
  propLogic1 _ _ fact802 (fun _ ↦ «conditional_rule.completely-metrizable-implies-baire» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp77)) :=
  propLogic68 _ _ _ fact803 («conditional_rule.sum-completely-metrizable» (X := (Topology.WithUpper
    ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(TopologyByExample.CountablyMetacompactSpace (sp77)) :=
  propLogic68 _ _ _ Shared01.fact944 («conditional_rule.sum-countably-metacompact» (X :=
    (Topology.WithUpper ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(CompactSpace (sp77)) :=
  propLogic68 _ _ _ Shared01.fact938 («conditional_rule.sum-compact» (X := (Topology.WithUpper ℝ))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(ParacompactSpace (sp77)) :=
  propLogic68 _ _ _ Shared01.fact954 («conditional_rule.sum-paracompact» (X := (Topology.WithUpper
    ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : T0Space (sp34) :=
  propLogic184 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact81 Shared01.fact82
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(T1Space (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact83
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(T2Space (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact39
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(T25Space (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact65
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact66
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : ¬(RegularSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact51
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact52
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(NormalSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact75
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : ¬(CompletelyNormalSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact50
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension
    (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact77
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension
    (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : PreconnectedSpace (sp34) :=
  propLogic185 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact182 Shared01.fact54
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : TopologyByExample.PathPreconnectedSpace (sp34) :=
  propLogic184 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact181 Shared01.fact53
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension
    (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact36
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension
    (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : LocallyConnectedSpace (sp34) :=
  propLogic184 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact207 fact602
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension
    (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : LocallyPathConnectedSpace (sp34) :=
  propLogic184 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact206 fact601
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact70
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  propLogic186 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic8 _ _ _ fact819 fact824 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic8 _ _ _ fact821 fact824 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact85
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact84
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact86
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension
    (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact63
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension
    (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact80
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : ¬(DiscreteTopology (sp34)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact64
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact40
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact41
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(TopologyByExample.CountablyMetacompactSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact61
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(CompactSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact38
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(ParacompactSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact69 Shared01.fact76
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.ClosedExtension
    (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : ¬(T0Space (sp36)) :=
  propLogic47 _ _ Shared00.fact979 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(T1Space (sp36)) :=
  propLogic1 _ _ fact838 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : TopologyByExample.PathPreconnectedSpace (sp36) :=
  propLogic45 _ _ _ Shared00.fact979 Shared00.fact968
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic24 _ _ Shared00.fact979 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(T2Space (sp36)) :=
  propLogic10 _ _ _ fact840 fact841 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(T25Space (sp36)) :=
  propLogic1 _ _ fact842 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic0 _ _ fact843 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : RegularSpace (sp36) :=
  propLogic45 _ _ _ Shared00.fact979 Shared00.fact983
    («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : CompletelyRegularSpace (sp36) :=
  propLogic43 _ _ _ Shared00.fact979 Shared00.fact970
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(NormalSpace (sp36)) :=
  propLogic46 _ _ _ Shared00.fact979 fact409 («conditional_rule.indiscrete-tail-blowup-normal» (X
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic44 _ _ _ Shared00.fact979 fact412
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic46 _ _ _ Shared00.fact979 fact415
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : PreconnectedSpace (sp36) :=
  propLogic43 _ _ _ Shared00.fact979 Shared00.fact971
    («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : LocallyConnectedSpace (sp36) :=
  propLogic45 _ _ _ Shared00.fact979 Shared00.fact982
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : LocallyPathConnectedSpace (sp36) :=
  propLogic45 _ _ _ Shared00.fact979 Shared00.fact980
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic47 _ _ Shared00.fact979
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  propLogic24 _ _ Shared00.fact979 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic1 _ _ fact854 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  propLogic47 _ _ Shared00.fact979
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic47 _ _ Shared00.fact979
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic0 _ _ fact857 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic1 _ _ fact842 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic47 _ _ Shared00.fact979 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic0 _ _ fact838 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp36)))

private theorem fact862 : ¬(WeaklyLocallyCompactSpace (sp36)) :=
  propLogic46 _ _ _ Shared00.fact979 Shared00.fact973
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(DiscreteTopology (sp36)) :=
  propLogic0 _ _ fact862 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic0 _ _ fact849 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic0 _ _ fact864 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(TopologyByExample.CountablyMetacompactSpace (sp36)) :=
  propLogic44 _ _ _ Shared00.fact979 Shared00.fact972
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(CompactSpace (sp36)) :=
  propLogic44 _ _ _ Shared00.fact979 fact449 («conditional_rule.indiscrete-tail-blowup-compact» (X
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(ParacompactSpace (sp36)) :=
  propLogic46 _ _ _ Shared00.fact979 fact452 («conditional_rule.indiscrete-tail-blowup-paracompact»
    (X := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic45 _ _ _ Shared01.fact369 Shared01.fact371
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.RudinArcSpace)))

private theorem fact870 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ)) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (Topology.WithUpper ℕ)))

private theorem fact871 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))) :=
  propLogic47 _ _ Shared03.fact1083 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : ¬(T0Space (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact871 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))) :=
  propLogic1 _ _ fact871 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(T1Space (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact873 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : WeaklyLocallyCompactSpace (Topology.WithUpper ℕ) :=
  (by
    let X := ℕ
    exact (TopologyByExample.RightOrderTopologies.weaklyLocallyCompactSpace))

private theorem fact876 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ)) :=
  propLogic81 _ _ _ Shared03.fact1083 fact875
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (Topology.WithUpper
    ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ))) :=
  propLogic84 _ _ _ Shared03.fact1083 Shared03.fact1068
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))) :=
  propLogic39 _ _ _ fact876 fact877 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(T2Space (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact878 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))) :=
  propLogic1 _ _ fact878 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : ¬(T25Space (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact880 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) :=
  propLogic0 _ _ fact880 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact870 fact882
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : ¬(RegularSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact877 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ))) :=
  propLogic120 _ _ _ Shared03.fact1083 Shared03.fact1069
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : ¬(CompletelyRegularSpace (sp8)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact870 fact885
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ)) :=
  propLogic81 _ _ _ Shared03.fact1083 Shared03.fact1084
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : NormalSpace (sp8) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact870 Shared03.fact578 fact887
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ)) :=
  propLogic61 _ _ _ Shared03.fact1083 Shared03.fact1066
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : CompletelyNormalSpace (sp8) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact870 Shared03.fact564 fact889
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ))) :=
  propLogic84 _ _ _ Shared03.fact1083 Shared03.fact1092
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact891
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ)) :=
  propLogic61 _ _ _ Shared03.fact1083 Shared03.fact1072
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : PreconnectedSpace (sp8) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact870 Shared03.fact570 fact893
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)) :=
  propLogic81 _ _ _ Shared03.fact1083 Shared03.fact1071
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : TopologyByExample.PathPreconnectedSpace (sp8) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact870 Shared03.fact569 fact895
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : ¬(TopologyByExample.ArcConnectedSpace (Topology.WithUpper ℕ)) :=
  propLogic12 _ _ _ Shared03.fact1073 Shared03.fact1080 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (Topology.WithUpper ℕ)))

private theorem fact898 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) :=
  propLogic120 _ _ _ Shared03.fact1083 fact897
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact870 fact898 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ))))

private theorem fact900 : LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ)) :=
  propLogic81 _ _ _ Shared03.fact1083 Shared03.fact1086
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : LocallyConnectedSpace (sp8) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact870 Shared03.fact577 fact900
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

private theorem fact902 : LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ)) :=
  propLogic81 _ _ _ Shared03.fact1083 Shared03.fact1085
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (Topology.WithUpper
    ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : LocallyPathConnectedSpace (sp8) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact870 Shared03.fact576 fact902
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

private theorem fact904 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) :=
  propLogic47 _ _ Shared03.fact1083
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (Topology.WithUpper
    ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact904
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) :=
  propLogic24 _ _ Shared03.fact1083 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X
    := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) :=
  propLogic1 _ _ fact906 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  have _h1882 : Nontrivial TopologyByExample.MixedRay := condition573
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact870 Shared03.fact570 fact893 fact907
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact908 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

private theorem fact910 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) :=
  propLogic47 _ _ Shared03.fact1083
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (Topology.WithUpper
    ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact910
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

private theorem fact912 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) :=
  propLogic47 _ _ Shared03.fact1083
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact912
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ))) :=
  propLogic0 _ _ fact912 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact914
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ))) :=
  propLogic1 _ _ fact878 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact916
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

private theorem fact918 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ))) :=
  propLogic47 _ _ Shared03.fact1083 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact918
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) :=
  propLogic0 _ _ fact871 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact920 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ))) :=
  propLogic0 _ _ fact918 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(DiscreteTopology (sp8)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact870 fact922 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) :=
  propLogic0 _ _ fact877 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact870 fact924 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) :=
  propLogic0 _ _ fact924 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact870 fact926
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : ¬(TopologyByExample.CountablyMetacompactSpace (sp8)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact870 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : ¬(CompactSpace (sp8)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact870 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(ParacompactSpace (sp8)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact870 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)) :=
  propLogic123 _ _ _ _ _ fact623 Shared03.fact413 fact624 Shared00.fact133
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : T0Space (sp2) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact565 fact932
    («conditional_rule.wedge-t0» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(T1Space (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact560 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(T2Space (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact561 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(T25Space (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact572
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact573
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : ¬(RegularSpace (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)) :=
  propLogic123 _ _ _ _ _ fact623 Shared03.fact413 fact634 Shared03.fact469
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℕ))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : NormalSpace (sp2) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact578 fact940
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)) :=
  propLogic121 _ _ _ _ _ fact623 Shared03.fact413 fact638 Shared03.fact430
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : CompletelyNormalSpace (sp2) :=
  propLogic185 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact564 fact942
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)) :=
  propLogic121 _ _ _ _ _ fact623 Shared03.fact413 fact643 Shared03.fact439
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : PreconnectedSpace (sp2) :=
  propLogic185 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact570 fact945
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)) :=
  propLogic123 _ _ _ _ _ fact623 Shared03.fact413 fact642 Shared03.fact438
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact569 fact947
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) :=
  propLogic150 _ _ _ _ _ fact623 Shared03.fact413 fact649 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : ¬(TopologyByExample.ArcConnectedSpace (sp2)) :=
  propLogic192 _ _ _ _ _ Shared03.fact574 fact931 fact949 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)) :=
  propLogic123 _ _ _ _ _ fact623 Shared03.fact413 fact653 Shared03.fact420
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : LocallyConnectedSpace (sp2) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact577 fact951
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)) :=
  propLogic123 _ _ _ _ _ fact623 Shared03.fact413 fact652 Shared03.fact419
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : LocallyPathConnectedSpace (sp2) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact576 fact953
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) :=
  propLogic124 _ _ _ _ _ fact623 Shared03.fact413 fact658
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact931 fact955
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

private theorem condition957 : Nontrivial TopologyByExample.LongLine := by
  have h1983 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h1983

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))) :=
  have _h1984 : Nontrivial TopologyByExample.LongLine := condition957
  propLogic69 _ _ _ _ _ _ fact623 Shared03.fact413 fact643 Shared03.fact439 fact662
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) :=
  propLogic1 _ _ fact958 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  have _h1987 : Nontrivial TopologyByExample.MixedRay := condition573
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact570 fact945 fact959
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact960 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact583
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact585
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact584
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact586
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact587
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact581
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : ¬(DiscreteTopology (sp2)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact571
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact562
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact563
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : ¬(TopologyByExample.CountablyMetacompactSpace (sp2)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : ¬(CompactSpace (sp2)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(ParacompactSpace (sp2)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact931 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : PreconnectedSpace (sp35) :=
  propLogic43 _ _ _ Shared00.fact979 Shared00.fact971
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : TopologyByExample.PathPreconnectedSpace (sp35) :=
  propLogic45 _ _ _ Shared00.fact979 Shared00.fact968
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : TopologyByExample.ArcConnectedSpace (sp35) :=
  propLogic43 _ _ _ Shared00.fact979 Shared00.fact969
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic24 _ _ Shared00.fact979 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact977 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  propLogic47 _ _ Shared00.fact979
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : TopologyByExample.HasClosedPoint (sp40) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(T0Space (sp40)) :=
  propLogic47 _ _ fact218 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(T0Space (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact981 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(T1Space (sp40)) :=
  propLogic1 _ _ fact981 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : ¬(T1Space (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact983 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : WeaklyLocallyCompactSpace (sp40) :=
  propLogic81 _ _ _ fact218 fact224
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : ¬(RegularSpace (sp40)) :=
  propLogic84 _ _ _ fact218 fact322 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : ¬(T2Space (sp40)) :=
  propLogic39 _ _ _ fact985 fact986 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : ¬(T2Space (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact987 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(T25Space (sp40)) :=
  propLogic1 _ _ fact987 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(T25Space (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact989 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  propLogic0 _ _ fact989 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact980 fact991
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(RegularSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact986 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(CompletelyRegularSpace (sp40)) :=
  propLogic120 _ _ _ fact218 fact325 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact980 fact994
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : NormalSpace (sp40) :=
  propLogic81 _ _ _ fact218 fact329 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : NormalSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact578 fact996
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : CompletelyNormalSpace (sp40) :=
  propLogic61 _ _ _ fact218 fact328 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : CompletelyNormalSpace (sp7) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact564 fact998
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(PerfectlyNormalSpace (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic0 _ _ fact307 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic84 _ _ _ fact218 fact1000 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact1001
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : PreconnectedSpace (sp40) :=
  propLogic61 _ _ _ fact218 fact254 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : PreconnectedSpace (sp7) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact570 fact1003
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : TopologyByExample.PathPreconnectedSpace (sp40) :=
  propLogic81 _ _ _ fact218 fact253 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : TopologyByExample.PathPreconnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact569 fact1005
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : TopologyByExample.ArcConnectedSpace (sp40) :=
  propLogic61 _ _ _ fact218 fact252 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : TopologyByExample.ArcConnectedSpace (sp7) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact555 fact1007
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : LocallyConnectedSpace (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  propLogic3 _ _ fact262 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : LocallyConnectedSpace (sp40) :=
  propLogic81 _ _ _ fact218 fact1009 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : LocallyConnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact577 fact1010
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : LocallyPathConnectedSpace (sp40) :=
  propLogic81 _ _ _ fact218 fact262
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : LocallyPathConnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact576 fact1012
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic47 _ _ fact218 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact1014
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic24 _ _ fact218 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact1016 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  have _h2104 : Nontrivial TopologyByExample.MixedRay := condition573
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact570 fact1003 fact1017
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact1018 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  propLogic47 _ _ fact218 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact1020
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic47 _ _ fact218 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact1022
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic0 _ _ fact1022 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact1024
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic1 _ _ fact987 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact1026
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic47 _ _ fact218 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact1028
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic0 _ _ fact981 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact1030 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : ¬(DiscreteTopology (sp40)) :=
  propLogic0 _ _ fact1028 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : ¬(DiscreteTopology (sp7)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact980 fact1032 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic0 _ _ fact986 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact980 fact1034 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic0 _ _ fact1034 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact980 fact1036
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(TopologyByExample.CountablyMetacompactSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(CompactSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(ParacompactSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact980 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : T0Space (sp69) :=
  propLogic137 _ _ _ Shared03.fact182 Shared01.fact957 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(T1Space (sp69)) :=
  propLogic93 _ _ _ Shared01.fact958 («conditional_rule.sum-t1» (X := (TopologyByExample.HalfDisc))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(T2Space (sp69)) :=
  propLogic93 _ _ _ fact75 («conditional_rule.sum-t2» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(T25Space (sp69)) :=
  propLogic93 _ _ _ fact77 («conditional_rule.sum-urysohn» (X := (TopologyByExample.HalfDisc)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  propLogic93 _ _ _ fact79 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(RegularSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact162 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(CompletelyRegularSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : ¬(NormalSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact166 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(CompletelyNormalSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(PerfectlyNormalSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1051 : Nonempty TopologyByExample.HalfDisc := by
  have h2171 : Nonempty TopologyByExample.HalfDisc := inferInstance
  exact h2171

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(PreconnectedSpace (sp69)) :=
  have _h2172 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2173 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(TopologyByExample.PathPreconnectedSpace (sp69)) :=
  have _h2176 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2177 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.HalfDisc)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(TopologyByExample.ArcConnectedSpace (sp69)) :=
  propLogic0 _ _ fact1053 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : LocallyConnectedSpace (sp69) :=
  propLogic137 _ _ _ Shared03.fact178 Shared01.fact952 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : LocallyPathConnectedSpace (sp69) :=
  propLogic137 _ _ _ Shared03.fact177 Shared01.fact951
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : TopologyByExample.LocallyArcConnectedSpace (sp69) :=
  propLogic137 _ _ _ Shared03.fact176 Shared01.fact950
    («conditional_rule.sum-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  propLogic0 _ _ fact1052 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic8 _ _ _ fact1055 fact1053 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  have _h2192 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2193 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.HalfDisc))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact183 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(ZeroDimensionalSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact186 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact181 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : ¬(DiscreteTopology (sp69)) :=
  propLogic68 _ _ _ Shared03.fact172 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact163 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard13
