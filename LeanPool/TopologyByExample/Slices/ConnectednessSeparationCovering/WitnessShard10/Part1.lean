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
import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Spaces.NiemytzkiPlane
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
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
public import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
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
import LeanPool.TopologyByExample.Theorems.PolishBiconnectedDispersion
import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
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
import LeanPool.TopologyByExample.Theorems.TangentDiscArcs
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.UpperPlaneMetacompactExamples
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard10

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := (TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := (TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := (TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := (TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := (TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := (Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := (TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := (TopologyByExample.HewittCondensedComb) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := (TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := (TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := (TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := (TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := (TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := (TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := (TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := (TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := (TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := (TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := (TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := (TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := (TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := (TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := (TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := (TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := (WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := (ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := (TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ)
    ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (ℕ × WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := (WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := (TopologyByExample.OmegaOne) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := ℕ → (ℕ × WithTopology Bool ⊤)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : ¬(T0Space (sp40)) :=
  propLogic93 _ _ _ Shared03.fact652 («conditional_rule.sum-t0» (X := (TopologyByExample.Mysior))
    (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : ¬(T1Space (sp40)) :=
  propLogic93 _ _ _ Shared03.fact654 («conditional_rule.sum-t1» (X := (TopologyByExample.Mysior))
    (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : ¬(T2Space (sp40)) :=
  propLogic93 _ _ _ Shared03.fact655 («conditional_rule.sum-t2» (X := (TopologyByExample.Mysior))
    (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : ¬(T25Space (sp40)) :=
  propLogic93 _ _ _ Shared03.fact664 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  propLogic93 _ _ _ Shared03.fact626 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(RegularSpace (sp40)) :=
  propLogic93 _ _ _ Shared03.fact647 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(CompletelyRegularSpace (sp40)) :=
  propLogic68 _ _ _ Shared03.fact973 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(NormalSpace (sp40)) :=
  propLogic68 _ _ _ Shared03.fact970 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(CompletelyNormalSpace (sp40)) :=
  propLogic68 _ _ _ Shared03.fact971 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic68 _ _ _ Shared03.fact964 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

private theorem condition10 : Nonempty TopologyByExample.Mysior := by
  have h22 : Nonempty TopologyByExample.Mysior := ⟨TopologyByExample.Mysior.infty⟩
  exact h22

private theorem condition11 : Nonempty (Topology.WithUpper ℕᵒᵈ) := by
  have h26 : Nontrivial ℕᵒᵈ := inferInstanceAs (Nontrivial ℕ)
  let : Nontrivial ℕᵒᵈ := h26
  have h27 : Nonempty ℕᵒᵈ := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h26
    exact (inferInstance))
  let : Nonempty ℕᵒᵈ := h27
  have h25 : Nonempty (Topology.WithUpper ℕᵒᵈ) := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h26
    let h_nonempty := h27
    exact (inferInstance))
  exact h25

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition12 : Nonempty (WithTopology Bool ⊤) := by
  have h30 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h30
  have h29 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h30
    exact (inferInstance))
  exact h29

private theorem condition13 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := by
  have h28 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  let : Nonempty (Topology.WithUpper ℕᵒᵈ) := h28
  have h31 : Nonempty (WithTopology Bool ⊤) := condition12
  let : Nonempty (WithTopology Bool ⊤) := h31
  have h24 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := inferInstance
  exact h24

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(PreconnectedSpace (sp40)) :=
  have _h23 : Nonempty TopologyByExample.Mysior := condition10
  have _h32 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(TopologyByExample.PathPreconnectedSpace (sp40)) :=
  have _h35 : Nonempty TopologyByExample.Mysior := condition10
  have _h36 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic0 _ _ fact15 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(LocallyConnectedSpace (sp40)) :=
  propLogic68 _ _ _ Shared03.fact982 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic68 _ _ _ Shared00.fact703 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic68 _ _ _ Shared00.fact701 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic0 _ _ fact14 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact20 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  have _h51 : Nonempty TopologyByExample.Mysior := condition10
  have _h52 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Mysior)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic93 _ _ _ Shared03.fact660 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic93 _ _ _ Shared03.fact658 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic93 _ _ _ Shared03.fact662 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic68 _ _ _ Shared00.fact715 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic93 _ _ _ Shared03.fact648 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(DiscreteTopology (sp40)) :=
  propLogic68 _ _ _ Shared03.fact981 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic68 _ _ _ Shared00.fact687 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic68 _ _ _ Shared00.fact688 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(TopologyByExample.CountablyMetacompactSpace (sp40)) :=
  propLogic93 _ _ _ Shared03.fact618 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : ¬(CompactSpace (sp40)) :=
  propLogic68 _ _ _ Shared03.fact961 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : ¬(ParacompactSpace (sp40)) :=
  propLogic68 _ _ _ Shared03.fact987 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Mysior)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : T0Space (sp62) :=
  propLogic138 _ _ _ Shared03.fact1152 Shared01.fact931 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : T1Space (sp62) :=
  propLogic138 _ _ _ Shared03.fact1165 Shared01.fact920 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : T2Space (sp62) :=
  propLogic138 _ _ _ Shared03.fact1141 Shared01.fact919 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : T25Space (sp62) :=
  propLogic138 _ _ _ Shared03.fact1173 Shared01.fact918 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : TopologyByExample.FunctionallyHausdorffSpace (sp62) :=
  propLogic138 _ _ _ Shared03.fact1153 Shared01.fact917
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(RegularSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact905 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(CompletelyRegularSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact911 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(NormalSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact909 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact910 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact1136 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition44 : Nonempty TopologyByExample.OmegaOne := by
  have h97 : Nonempty TopologyByExample.OmegaOne := inferInstance
  exact h97

private theorem condition45 : Nonempty TopologyByExample.RadialPlane := by
  have h99 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h99

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(PreconnectedSpace (sp62)) :=
  have _h98 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h100 : Nonempty TopologyByExample.RadialPlane := condition45
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h103 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h104 : Nonempty TopologyByExample.RadialPlane := condition45
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.OmegaOne)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact47 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(LocallyConnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(LocallyPathConnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact561 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact46 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact933 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic12 _ _ _ fact35 fact53 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h121 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h122 : Nonempty TopologyByExample.RadialPlane := condition45
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.OmegaOne))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact932 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact934 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact935 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact929 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(DiscreteTopology (sp62)) :=
  propLogic100 _ _ _ Shared01.fact558 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact1137 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact1138 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : ¬(TopologyByExample.CountablyMetacompactSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : ¬(CompactSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact1159 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(ParacompactSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : T0Space (sp42) :=
  propLogic137 _ _ _ Shared03.fact1152 Shared03.fact248 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : T1Space (sp42) :=
  propLogic137 _ _ _ Shared03.fact1165 Shared03.fact230 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : T2Space (sp42) :=
  propLogic137 _ _ _ Shared03.fact1141 Shared03.fact226 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : T25Space (sp42) :=
  propLogic137 _ _ _ Shared03.fact1173 Shared03.fact262 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact249 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : RegularSpace (sp42) :=
  propLogic137 _ _ _ Shared03.fact1143 Shared03.fact257 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact250 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : ¬(NormalSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact246 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact247 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact240 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

private theorem condition76 : Nonempty TopologyByExample.HewittCondensedRudinArc := by
  have h166 : Nonempty TopologyByExample.HewittCondensedRudinArc := inferInstance
  exact h166

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : ¬(PreconnectedSpace (sp42)) :=
  have _h165 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h167 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition76
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(TopologyByExample.PathPreconnectedSpace (sp42)) :=
  have _h170 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h171 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition76
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.OmegaOne)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic0 _ _ fact78 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(LocallyConnectedSpace (sp42)) :=
  propLogic68 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic68 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic68 _ _ _ Shared01.fact561 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic0 _ _ fact77 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact260 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic12 _ _ _ fact67 fact84 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  have _h188 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h189 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition76
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.OmegaOne))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact258 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact261 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact263 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact259 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(DiscreteTopology (sp42)) :=
  propLogic93 _ _ _ Shared03.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact241 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact242 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : ¬(TopologyByExample.CountablyMetacompactSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact235 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(CompactSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact238 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : ¬(ParacompactSpace (sp42)) :=
  propLogic93 _ _ _ Shared03.fact255 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(T0Space (sp29)) :=
  propLogic93 _ _ _ Shared03.fact652 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(T1Space (sp29)) :=
  propLogic68 _ _ _ Shared02.fact548 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(T2Space (sp29)) :=
  propLogic68 _ _ _ Shared02.fact550 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : ¬(T25Space (sp29)) :=
  propLogic68 _ _ _ Shared02.fact554 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact537 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(RegularSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact526 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(CompletelyRegularSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact527 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : NormalSpace (sp29) :=
  propLogic137 _ _ _ Shared02.fact544 Shared03.fact640 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact524 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact546 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition107 : Nonempty TopologyByExample.IntegerBroom := by
  have h232 : Nonempty TopologyByExample.IntegerBroom := inferInstance
  exact h232

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : ¬(PreconnectedSpace (sp29)) :=
  have _h233 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h234 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(TopologyByExample.PathPreconnectedSpace (sp29)) :=
  have _h237 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h238 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.IntegerBroom))
    (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic0 _ _ fact109 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : ¬(LocallyConnectedSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact534 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(LocallyPathConnectedSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact541 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact542 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic0 _ _ fact108 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic1 _ _ fact114 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  have _h253 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h254 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact552 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact551 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact553 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact555 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact547 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(DiscreteTopology (sp29)) :=
  propLogic68 _ _ _ Shared02.fact535 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact543 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic68 _ _ _ Shared02.fact523 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(TopologyByExample.CountablyMetacompactSpace (sp29)) :=
  propLogic93 _ _ _ Shared03.fact618 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : ¬(CompactSpace (sp29)) :=
  propLogic93 _ _ _ Shared03.fact594 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(ParacompactSpace (sp29)) :=
  propLogic93 _ _ _ Shared03.fact643 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(T0Space (sp36)) :=
  propLogic100 _ _ _ Shared03.fact652 («conditional_rule.sum-t0» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : ¬(T1Space (sp36)) :=
  propLogic100 _ _ _ Shared03.fact654 («conditional_rule.sum-t1» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(T2Space (sp36)) :=
  propLogic100 _ _ _ Shared03.fact655 («conditional_rule.sum-t2» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(T25Space (sp36)) :=
  propLogic100 _ _ _ Shared03.fact664 («conditional_rule.sum-urysohn» (X := (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact626 («conditional_rule.sum-functionally-hausdorff» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(RegularSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact647 («conditional_rule.sum-regular» (X := (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact611 («conditional_rule.sum-completely-regular» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : NormalSpace (sp36) :=
  propLogic138 _ _ _ Shared03.fact640 Shared03.fact1157 («conditional_rule.sum-normal» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : CompletelyNormalSpace (sp36) :=
  propLogic138 _ _ _ Shared03.fact604 Shared03.fact1156 («conditional_rule.sum-completely-normal»
    (X := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact646 («conditional_rule.sum-perfectly-normal» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(PreconnectedSpace (sp36)) :=
  have _h299 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h300 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : ¬(TopologyByExample.PathPreconnectedSpace (sp36)) :=
  have _h303 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h304 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic0 _ _ fact139 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(LocallyConnectedSpace (sp36)) :=
  propLogic97 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : ¬(LocallyPathConnectedSpace (sp36)) :=
  propLogic97 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact627 («conditional_rule.sum-locally-arc-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  propLogic0 _ _ fact138 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic1 _ _ fact144 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  have _h319 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h320 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact660 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact658 («conditional_rule.sum-totally-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact662 («conditional_rule.sum-totally-separated» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact666 («conditional_rule.sum-zero-dimensional» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact648 («conditional_rule.sum-scattered» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(DiscreteTopology (sp36)) :=
  propLogic100 _ _ _ Shared03.fact622 («conditional_rule.sum-discrete» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact638 («conditional_rule.sum-metrizable» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact601 («conditional_rule.sum-completely-metrizable» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(TopologyByExample.CountablyMetacompactSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact618 («conditional_rule.sum-countably-metacompact» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(CompactSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact594 («conditional_rule.sum-compact» (X := (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(ParacompactSpace (sp36)) :=
  propLogic100 _ _ _ Shared03.fact643 («conditional_rule.sum-paracompact» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(T0Space (sp33)) :=
  propLogic93 _ _ _ Shared03.fact652 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(T1Space (sp33)) :=
  propLogic93 _ _ _ Shared03.fact654 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(T2Space (sp33)) :=
  propLogic93 _ _ _ Shared03.fact655 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(T25Space (sp33)) :=
  propLogic68 _ _ _ Shared01.fact483 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  propLogic68 _ _ _ Shared01.fact484 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(RegularSpace (sp33)) :=
  propLogic68 _ _ _ Shared02.fact807 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic68 _ _ _ Shared02.fact808 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(NormalSpace (sp33)) :=
  propLogic68 _ _ _ Shared02.fact809 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(CompletelyNormalSpace (sp33)) :=
  propLogic68 _ _ _ Shared02.fact810 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic68 _ _ _ Shared01.fact492 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

private theorem condition168 : Nonempty TopologyByExample.KirchSpace := by
  have h365 : Nonempty TopologyByExample.KirchSpace := inferInstance
  exact h365

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : ¬(PreconnectedSpace (sp33)) :=
  have _h366 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h367 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  have _h370 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h371 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KirchSpace)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic0 _ _ fact170 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : LocallyConnectedSpace (sp33) :=
  propLogic137 _ _ _ Shared02.fact826 Shared03.fact632 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic68 _ _ _ Shared02.fact828 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic68 _ _ _ Shared02.fact824 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  propLogic0 _ _ fact169 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic8 _ _ _ fact172 fact170 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  have _h386 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h387 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic93 _ _ _ Shared03.fact660 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic68 _ _ _ Shared01.fact496 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic68 _ _ _ Shared01.fact497 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic68 _ _ _ Shared01.fact498 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic68 _ _ _ Shared02.fact836 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(DiscreteTopology (sp33)) :=
  propLogic68 _ _ _ Shared02.fact823 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic68 _ _ _ Shared01.fact472 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic68 _ _ _ Shared01.fact473 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(TopologyByExample.CountablyMetacompactSpace (sp33)) :=
  propLogic93 _ _ _ Shared03.fact618 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(CompactSpace (sp33)) :=
  propLogic68 _ _ _ Shared01.fact471 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(ParacompactSpace (sp33)) :=
  propLogic68 _ _ _ Shared01.fact490 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : T0Space TopologyByExample.OmegaOneTailKirch :=
    TopologyByExample.OmegaOneTailKirch.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : T0Space (sp61) :=
  propLogic138 _ _ _ Shared01.fact957 fact189 («conditional_rule.sum-t0» (X := (Topology.WithUpper
    ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailKirch := TopologyByExample.OmegaOneTailKirch.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(CompactSpace TopologyByExample.OmegaOneTailKirch) :=
    TopologyByExample.OmegaOneTailKirch.not_compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(TopologyByExample.HasClosedPoint TopologyByExample.OmegaOneTailKirch) :=
  propLogic7 _ _ _ fact191 fact192 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition194 : Nonempty TopologyByExample.OmegaOneTailKirch := by
  have h417 : Nonempty TopologyByExample.OmegaOneTailKirch :=
    TopologyByExample.OmegaOneTailKirch.nonempty
  exact h417

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(T1Space TopologyByExample.OmegaOneTailKirch) :=
  have _h418 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic1 _ _ fact193 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(T1Space (sp61)) :=
  propLogic97 _ _ _ fact195 («conditional_rule.sum-t1» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailKirch :=
  propLogic3 _ _ fact191 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailKirch) :=
    TopologyByExample.OmegaOneTailKirch.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : ¬(T2Space TopologyByExample.OmegaOneTailKirch) :=
  propLogic10 _ _ _ fact197 fact198 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : ¬(T2Space (sp61)) :=
  propLogic97 _ _ _ fact199 («conditional_rule.sum-t2» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(T25Space TopologyByExample.OmegaOneTailKirch) :=
  propLogic1 _ _ fact199 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(T25Space (sp61)) :=
  propLogic97 _ _ _ fact201 («conditional_rule.sum-urysohn» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailKirch :=
  propLogic3 _ _ fact191 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailKirch) :=
    TopologyByExample.OmegaOneTailKirch.not_biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(Subsingleton TopologyByExample.OmegaOneTailKirch) :=
  propLogic1 _ _ fact204 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailKirch) :=
  propLogic12 _ _ _ fact203 fact205 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  propLogic97 _ _ _ fact206 («conditional_rule.sum-functionally-hausdorff» (X :=
    (Topology.WithUpper ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailKirch) :=
  propLogic1 _ _ fact192 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(R0Space TopologyByExample.OmegaOneTailKirch) :=
  propLogic7 _ _ _ fact191 fact208 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(RegularSpace TopologyByExample.OmegaOneTailKirch) :=
  propLogic1 _ _ fact209 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(RegularSpace (sp61)) :=
  propLogic97 _ _ _ fact210 («conditional_rule.sum-regular» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailKirch) :=
  propLogic2 _ _ _ fact203 fact208 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(CompletelyRegularSpace (sp61)) :=
  propLogic97 _ _ _ fact212 («conditional_rule.sum-completely-regular» (X := (Topology.WithUpper
    ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : NormalSpace TopologyByExample.OmegaOneTailKirch :=
  propLogic3 _ _ fact191 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : NormalSpace (sp61) :=
  propLogic138 _ _ _ Shared01.fact953 fact214 («conditional_rule.sum-normal» (X :=
    (Topology.WithUpper ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(CompletelyNormalSpace TopologyByExample.OmegaOneTailKirch) :=
    TopologyByExample.OmegaOneTailKirch.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : ¬(CompletelyNormalSpace (sp61)) :=
  propLogic97 _ _ _ fact216 («conditional_rule.sum-completely-normal» (X := (Topology.WithUpper ℝ))
    (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailKirch) :=
  propLogic1 _ _ fact216 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : ¬(PerfectlyNormalSpace (sp61)) :=
  propLogic97 _ _ _ fact218 («conditional_rule.sum-perfectly-normal» (X := (Topology.WithUpper ℝ))
    (Y := (TopologyByExample.OmegaOneTailKirch)))

private theorem condition220 : Nonempty (Topology.WithUpper ℝ) := by
  have h463 : Nontrivial ℝ := inferInstance
  let : Nontrivial ℝ := h463
  have h464 : Nonempty ℝ := (by
    let X := ℝ
    let h_nontrivial := h463
    exact (inferInstance))
  let : Nonempty ℝ := h464
  have h462 : Nonempty (Topology.WithUpper ℝ) := (by
    let X := ℝ
    let h_nontrivial := h463
    let h_nonempty := h464
    exact (inferInstance))
  exact h462

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(PreconnectedSpace (sp61)) :=
  have _h465 : Nonempty (Topology.WithUpper ℝ) := condition220
  have _h466 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  have _h469 : Nonempty (Topology.WithUpper ℝ) := condition220
  have _h470 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact222 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : LocallyConnectedSpace TopologyByExample.OmegaOneTailKirch :=
    TopologyByExample.OmegaOneTailKirch.locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : LocallyConnectedSpace (sp61) :=
  propLogic138 _ _ _ Shared01.fact952 fact224 («conditional_rule.sum-locally-connected» (X :=
    (Topology.WithUpper ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : ¬(LocallyPathConnectedSpace TopologyByExample.OmegaOneTailKirch) :=
    TopologyByExample.OmegaOneTailKirch.not_locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : ¬(LocallyPathConnectedSpace (sp61)) :=
  propLogic97 _ _ _ fact226 («conditional_rule.sum-locally-path-connected» (X :=
    (Topology.WithUpper ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailKirch) :=
  propLogic0 _ _ fact226 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic97 _ _ _ fact228 («conditional_rule.sum-locally-arc-connected» (X := (Topology.WithUpper
    ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic0 _ _ fact221 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic8 _ _ _ fact225 fact222 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  have _h487 : Nonempty (Topology.WithUpper ℝ) := condition220
  have _h488 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailKirch) :=
  propLogic48 _ _ _ fact197 fact205 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  propLogic97 _ _ _ fact233 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Topology.WithUpper ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.OmegaOneTailKirch)
    := TopologyByExample.OmegaOneTailKirch.not_scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailKirch) :=
  propLogic0 _ _ fact235 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(TotallyDisconnectedSpace TopologyByExample.OmegaOneTailKirch) :=
  propLogic27 _ _ _ fact224 fact236 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : ¬(TotallyDisconnectedSpace (sp61)) :=
  propLogic97 _ _ _ fact237 («conditional_rule.sum-totally-disconnected» (X := (Topology.WithUpper
    ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailKirch) :=
  propLogic1 _ _ fact199 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(TotallySeparatedSpace (sp61)) :=
  propLogic97 _ _ _ fact239 («conditional_rule.sum-totally-separated» (X := (Topology.WithUpper ℝ))
    (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailKirch) :=
  propLogic9 _ _ _ fact224 fact226 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(ZeroDimensionalSpace (sp61)) :=
  propLogic97 _ _ _ fact241 («conditional_rule.sum-zero-dimensional» (X := (Topology.WithUpper ℝ))
    (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  propLogic97 _ _ _ fact235 («conditional_rule.sum-scattered» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact244 : ¬(DiscreteTopology (sp61)) :=
  propLogic97 _ _ _ fact236 («conditional_rule.sum-discrete» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.OmegaOneTailKirch) :=
  propLogic0 _ _ fact218 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic97 _ _ _ fact245 («conditional_rule.sum-metrizable» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailKirch) :=
  propLogic8 _ _ _ fact224 fact226 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic97 _ _ _ fact247 («conditional_rule.sum-completely-metrizable» (X := (Topology.WithUpper
    ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : ¬(TopologyByExample.CountablyMetacompactSpace (sp61)) :=
  propLogic100 _ _ _ Shared01.fact944 («conditional_rule.sum-countably-metacompact» (X :=
    (Topology.WithUpper ℝ)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(CompactSpace (sp61)) :=
  propLogic97 _ _ _ fact192 («conditional_rule.sum-compact» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : CountablyCompactSpace TopologyByExample.OmegaOneTailKirch :=
    TopologyByExample.OmegaOneTailKirch.countablyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailKirch) :=
  propLogic10 _ _ _ fact251 fact192 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : ¬(ParacompactSpace (sp61)) :=
  propLogic97 _ _ _ fact252 («conditional_rule.sum-paracompact» (X := (Topology.WithUpper ℝ)) (Y :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : ¬(T0Space (sp22)) :=
  propLogic97 _ _ _ Shared03.fact652 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(T1Space (sp22)) :=
  propLogic97 _ _ _ Shared03.fact654 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(T2Space (sp22)) :=
  propLogic97 _ _ _ Shared03.fact655 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(T25Space (sp22)) :=
  propLogic97 _ _ _ Shared03.fact664 («conditional_rule.sum-urysohn» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic97 _ _ _ Shared03.fact626 («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : ¬(RegularSpace (sp22)) :=
  propLogic97 _ _ _ Shared03.fact647 («conditional_rule.sum-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic97 _ _ _ Shared03.fact611 («conditional_rule.sum-completely-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : NormalSpace (sp22) :=
  propLogic138 _ _ _ Shared03.fact468 Shared03.fact640 («conditional_rule.sum-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : CompletelyNormalSpace (sp22) :=
  propLogic138 _ _ _ Shared03.fact429 Shared03.fact604 («conditional_rule.sum-completely-normal» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

private theorem condition264 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h549 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h549

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(PreconnectedSpace (sp22)) :=
  have _h550 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition264
  have _h551 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : ¬(TopologyByExample.PathPreconnectedSpace (sp22)) :=
  have _h554 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition264
  have _h555 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : ¬(TopologyByExample.ArcConnectedSpace (sp22)) :=
  propLogic0 _ _ fact266 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : LocallyConnectedSpace (sp22) :=
  propLogic138 _ _ _ Shared03.fact417 Shared03.fact632 («conditional_rule.sum-locally-connected» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  propLogic0 _ _ fact265 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic8 _ _ _ fact268 fact266 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  have _h570 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition264
  have _h571 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(DiscreteTopology (sp22)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : ¬(TopologyByExample.CountablyMetacompactSpace (sp22)) :=
  propLogic97 _ _ _ Shared03.fact618 («conditional_rule.sum-countably-metacompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : ¬(CompactSpace (sp22)) :=
  propLogic97 _ _ _ Shared03.fact594 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : ¬(ParacompactSpace (sp22)) :=
  propLogic97 _ _ _ Shared03.fact643 («conditional_rule.sum-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

private theorem fact285 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21))) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.OpenExtension (sp21))))

private theorem fact286 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (sp21)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X := (sp21)))

private theorem fact287 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic47 _ _ fact286 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(T0Space (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact287 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))))

private theorem fact289 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic1 _ _ fact287 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(T1Space (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact289 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension (sp21)) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21))) :=
  propLogic45 _ _ _ fact286 fact291
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition293 : Nonempty ℕ := by
  have h618 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h618
  have h617 : Nonempty ℕ := (by
    let X := ℕ
    let h_infinite := h618
    exact (inferInstance))
  exact h617

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition294 : Nonempty (ℕ × WithTopology Bool ⊤) := by
  have h619 : Nonempty ℕ := condition293
  let : Nonempty ℕ := h619
  have h620 : Nonempty (WithTopology Bool ⊤) := condition12
  let : Nonempty (WithTopology Bool ⊤) := h620
  have h616 : Nonempty (ℕ × WithTopology Bool ⊤) := inferInstance
  exact h616

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition295 : Nonempty (sp21) := by
  have h621 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  let : Nonempty (ℕ × WithTopology Bool ⊤) := h621
  have h615 : Nonempty (sp21) := inferInstance
  exact h615

private theorem fact296 : ¬(RegularSpace (TopologyByExample.OpenExtension (sp21))) :=
  have _h622 : Nonempty (sp21) := condition295
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic46 _ _ _ fact286 fact296 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic39 _ _ _ fact292 fact297 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(T2Space (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact298 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))))

private theorem fact300 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic1 _ _ fact298 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(T25Space (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact300 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))))

private theorem fact302 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic0 _ _ fact300 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact285 fact302
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : ¬(RegularSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact297 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (sp21))) :=
  have _h640 : Nonempty (sp21) := condition295
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic44 _ _ _ fact286 fact305 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact285 fact306
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : NormalSpace (TopologyByExample.OpenExtension (sp21)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21))) :=
  propLogic45 _ _ _ fact286 fact308 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : NormalSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact285 Shared01.fact387 fact309
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic100 _ _ _ Shared02.fact811 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

private theorem fact312 : ¬(CompletelyNormalSpace (TopologyByExample.OpenExtension (sp21))) :=
  propLogic13 _ _ fact311 («conditional_rule.open-extension-completely-normal» (X := (sp21)))

private theorem fact313 : ¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic44 _ _ _ fact286 fact312 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact285 fact313
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact315 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension (sp21))) :=
  have _h661 : Nonempty (sp21) := condition295
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (sp21)))

private theorem fact316 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic46 _ _ _ fact286 fact315 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact316
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact318 : PreconnectedSpace (TopologyByExample.OpenExtension (sp21)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (sp21)))

private theorem fact319 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21))) :=
  propLogic43 _ _ _ fact286 fact318 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : PreconnectedSpace (sp0) :=
  propLogic109 _ _ _ _ _ Shared01.fact369 fact285 Shared01.fact370 fact319
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact321 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (sp21)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (sp21)))

private theorem fact322 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21))) :=
  propLogic45 _ _ _ fact286 fact321 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact285 Shared01.fact372 fact322
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact324 : Countable (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) :=
  propLogic14 _ _ Shared02.fact797 («conditional_rule.open-extension-countable» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : Countable (sp21) :=
  propLogic138 _ _ _ fact324 Shared03.fact667 («conditional_rule.sum-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

private theorem fact326 : Countable (TopologyByExample.OpenExtension (sp21)) :=
  propLogic14 _ _ fact325 («conditional_rule.open-extension-countable» (X := (sp21)))

private theorem fact327 : ¬(DiscreteTopology (TopologyByExample.OpenExtension (sp21))) :=
  have _h688 : Nonempty (sp21) := condition295
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (sp21)))

private theorem fact328 : ¬(Subsingleton (TopologyByExample.OpenExtension (sp21))) :=
  propLogic1 _ _ fact327 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.OpenExtension (sp21))))

private theorem fact329 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (sp21))) :=
  propLogic12 _ _ _ fact326 fact328 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.OpenExtension (sp21))))

private theorem fact330 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic44 _ _ _ fact286 fact329 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : ¬(TopologyByExample.ArcConnectedSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact285 fact330 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : LocallyConnectedSpace (ℕ × WithTopology Bool ⊤) :=
  propLogic36 _ _ _ Shared02.fact265 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : LocallyConnectedSpace (sp21) :=
  propLogic138 _ _ _ Shared02.fact827 fact332 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

private theorem fact334 : LocallyConnectedSpace (TopologyByExample.OpenExtension (sp21)) :=
  propLogic14 _ _ fact333 («conditional_rule.open-extension-locally-connected» (X := (sp21)))

private theorem fact335 : LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21))) :=
  propLogic45 _ _ _ fact286 fact334 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : LocallyConnectedSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact285 Shared01.fact402 fact335
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic100 _ _ _ Shared02.fact829 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension (sp21))) :=
  propLogic13 _ _ fact337 («conditional_rule.open-extension-locally-path-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic46 _ _ _ fact286 fact338
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact339
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact341 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic47 _ _ fact286 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact341
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact343 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic24 _ _ fact286 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.OpenExtension (sp21))))

private theorem fact344 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic1 _ _ fact343 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem condition345 : Nontrivial TopologyByExample.RudinArcSpace := by
  have h721 : Nontrivial TopologyByExample.RudinArcSpace := inferInstance
  exact h721

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  have _h722 : Nontrivial TopologyByExample.RudinArcSpace := condition345
  propLogic110 _ _ _ _ _ _ Shared01.fact369 fact285 Shared01.fact370 fact319 fact344
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic1 _ _ fact346 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

private theorem fact348 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic47 _ _ fact286 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact348
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact350 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic47 _ _ fact286 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact350
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact352 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic0 _ _ fact350 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact352
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact354 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic1 _ _ fact298 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact354
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact356 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic47 _ _ fact286 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.OpenExtension (sp21))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact356
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem fact358 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic0 _ _ fact287 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact358 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))))

private theorem fact360 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic0 _ _ fact356 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(DiscreteTopology (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact285 fact360 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))))

private theorem fact362 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic0 _ _ fact297 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact285 fact362 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp21)))))

private theorem fact364 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))) :=
  propLogic8 _ _ _ fact335 fact339 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact285 fact364
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic111 _ _ _ _ _ Shared01.fact369 fact285 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(CompactSpace (sp0)) :=
  propLogic111 _ _ _ _ _ Shared01.fact369 fact285 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(ParacompactSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared01.fact369 fact285 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp21)))))

private theorem condition369 : Nonempty (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)) := by
  have h770 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    inferInstance
  exact h770

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(T0Space (sp8)) :=
  have _h769 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h771 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact652 («conditional_rule.product-t0» (X := (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(T1Space (sp8)) :=
  have _h774 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h775 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact654 («conditional_rule.product-t1» (X := (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(T2Space (sp8)) :=
  have _h778 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h779 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact655 («conditional_rule.product-t2» (X := (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(T25Space (sp8)) :=
  have _h782 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h783 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact664 («conditional_rule.product-urysohn» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  have _h786 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h787 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact626 («conditional_rule.product-functionally-hausdorff» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(RegularSpace (sp8)) :=
  have _h790 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h791 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact647 («conditional_rule.product-regular» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : ¬(CompletelyRegularSpace (sp8)) :=
  have _h794 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h795 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact611 («conditional_rule.product-completely-regular» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(NormalSpace (sp8)) :=
  have _h798 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared00.fact1042 («conditional_rule.product-normal-second-factor» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(CompletelyNormalSpace (sp8)) :=
  have _h801 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared00.fact1029 («conditional_rule.product-completely-normal-second-factor» (X
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(PerfectlyNormalSpace (sp8)) :=
  have _h804 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic28 _ _ Shared03.fact646 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : PreconnectedSpace (sp8) :=
  propLogic5 _ _ _ Shared03.fact616 Shared00.fact1031 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : TopologyByExample.PathPreconnectedSpace (sp8) :=
  propLogic5 _ _ _ Shared03.fact644 Shared00.fact1030 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))

private theorem fact382 : TopologyByExample.UltraconnectedSpace (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) :=
  propLogic6 _ _ _ Shared03.fact612 Shared03.fact695 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X := (Topology.WithUpper ℕᵒᵈ)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : TopologyByExample.ArcConnectedSpace (sp8) :=
  propLogic130 _ _ _ _ fact382 Shared00.fact1018 Shared00.fact1045
    («conditional_rule.product-ultraconnected-arc-connected» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : LocallyConnectedSpace (sp8) :=
  propLogic5 _ _ _ Shared03.fact632 Shared00.fact1033 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(LocallyPathConnectedSpace (sp8)) :=
  have _h817 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h818 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic97 _ _ _ Shared00.fact1041 («conditional_rule.product-locally-path-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic0 _ _ fact385 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  propLogic167 _ _ _ Shared03.fact651 Shared00.fact1044
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact387 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  have _h827 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h828 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic97 _ _ _ Shared00.fact1043 («conditional_rule.product-strongly-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  have _h831 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h832 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact660 («conditional_rule.product-totally-path-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(TotallyDisconnectedSpace (sp8)) :=
  have _h835 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h836 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact658 («conditional_rule.product-totally-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : ¬(TotallySeparatedSpace (sp8)) :=
  have _h839 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h840 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact662 («conditional_rule.product-totally-separated» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(ZeroDimensionalSpace (sp8)) :=
  have _h843 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h844 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact666 («conditional_rule.product-zero-dimensional» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  have _h847 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h848 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact648 («conditional_rule.product-scattered» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : ¬(DiscreteTopology (sp8)) :=
  have _h851 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic28 _ _ Shared03.fact622 («conditional_rule.product-discrete-first-factor» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  have _h854 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h855 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact638 («conditional_rule.product-metrizable» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  have _h858 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h859 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact601 («conditional_rule.product-completely-metrizable» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(TopologyByExample.CountablyMetacompactSpace (sp8)) :=
  have _h862 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic28 _ _ Shared03.fact618 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : ¬(CompactSpace (sp8)) :=
  have _h865 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h866 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic100 _ _ _ Shared03.fact594 («conditional_rule.product-compact» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : ¬(ParacompactSpace (sp8)) :=
  have _h869 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)) :=
    condition369
  propLogic28 _ _ Shared03.fact643 («conditional_rule.product-paracompact-first-factor» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : ¬(T0Space (sp27)) :=
  propLogic93 _ _ _ Shared03.fact652 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(T1Space (sp27)) :=
  propLogic93 _ _ _ Shared03.fact654 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(T2Space (sp27)) :=
  propLogic93 _ _ _ Shared03.fact655 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : ¬(T25Space (sp27)) :=
  propLogic93 _ _ _ Shared03.fact664 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic93 _ _ _ Shared03.fact626 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(RegularSpace (sp27)) :=
  propLogic93 _ _ _ Shared03.fact647 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic93 _ _ _ Shared03.fact611 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : NormalSpace (sp27) :=
  propLogic137 _ _ _ Shared00.fact260 Shared03.fact640 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic68 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic68 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition411 : Nonempty TopologyByExample.ContinuumCube := by
  have h892 : Nonempty TopologyByExample.ContinuumCube := inferInstance
  exact h892

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(PreconnectedSpace (sp27)) :=
  have _h893 : Nonempty TopologyByExample.ContinuumCube := condition411
  have _h894 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(TopologyByExample.PathPreconnectedSpace (sp27)) :=
  have _h897 : Nonempty TopologyByExample.ContinuumCube := condition411
  have _h898 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic0 _ _ fact413 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : LocallyConnectedSpace (sp27) :=
  propLogic137 _ _ _ Shared02.fact392 Shared03.fact632 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : LocallyPathConnectedSpace (sp27) :=
  propLogic137 _ _ _ Shared02.fact391 Shared03.fact633
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic93 _ _ _ Shared03.fact627 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  propLogic0 _ _ fact412 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic8 _ _ _ fact415 fact413 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  have _h913 : Nonempty TopologyByExample.ContinuumCube := condition411
  have _h914 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic68 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic68 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic68 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic68 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic68 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(DiscreteTopology (sp27)) :=
  propLogic68 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic68 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic68 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(TopologyByExample.CountablyMetacompactSpace (sp27)) :=
  propLogic93 _ _ _ Shared03.fact618 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(CompactSpace (sp27)) :=
  propLogic93 _ _ _ Shared03.fact594 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(ParacompactSpace (sp27)) :=
  propLogic93 _ _ _ Shared03.fact643 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(T0Space (sp17)) :=
  propLogic179 _ _ Shared03.fact652 («conditional_rule.sum-t0» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(T1Space (sp17)) :=
  propLogic179 _ _ Shared03.fact654 («conditional_rule.sum-t1» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(T2Space (sp17)) :=
  propLogic179 _ _ Shared03.fact655 («conditional_rule.sum-t2» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(T25Space (sp17)) :=
  propLogic179 _ _ Shared03.fact664 («conditional_rule.sum-urysohn» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact626 («conditional_rule.sum-functionally-hausdorff» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(RegularSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact647 («conditional_rule.sum-regular» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact611 («conditional_rule.sum-completely-regular» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : NormalSpace (sp17) :=
  propLogic178 _ _ Shared03.fact640 Shared03.fact640 («conditional_rule.sum-normal» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : CompletelyNormalSpace (sp17) :=
  propLogic178 _ _ Shared03.fact604 Shared03.fact604 («conditional_rule.sum-completely-normal» (X
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact646 («conditional_rule.sum-perfectly-normal» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(PreconnectedSpace (sp17)) :=
  have _h959 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h960 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(TopologyByExample.PathPreconnectedSpace (sp17)) :=
  have _h963 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h964 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic0 _ _ fact443 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : LocallyConnectedSpace (sp17) :=
  propLogic178 _ _ Shared03.fact632 Shared03.fact632 («conditional_rule.sum-locally-connected» (X
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : LocallyPathConnectedSpace (sp17) :=
  propLogic178 _ _ Shared03.fact633 Shared03.fact633 («conditional_rule.sum-locally-path-connected»
    (X := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact627 («conditional_rule.sum-locally-arc-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  propLogic0 _ _ fact442 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic8 _ _ _ fact445 fact443 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  have _h979 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  have _h980 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact660 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact658 («conditional_rule.sum-totally-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact662 («conditional_rule.sum-totally-separated» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact666 («conditional_rule.sum-zero-dimensional» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact648 («conditional_rule.sum-scattered» (X := (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : ¬(DiscreteTopology (sp17)) :=
  propLogic179 _ _ Shared03.fact622 («conditional_rule.sum-discrete» (X := (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact638 («conditional_rule.sum-metrizable» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact601 («conditional_rule.sum-completely-metrizable» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(TopologyByExample.CountablyMetacompactSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact618 («conditional_rule.sum-countably-metacompact» (X :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : ¬(CompactSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact594 («conditional_rule.sum-compact» (X := (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(ParacompactSpace (sp17)) :=
  propLogic179 _ _ Shared03.fact643 («conditional_rule.sum-paracompact» (X := (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition462 : Nonempty TopologyByExample.KhalimskyLine := by
  have h1006 : Nonempty TopologyByExample.KhalimskyLine := inferInstance
  exact h1006

private theorem fact463 : ¬(T0Space ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) :=
  have _h1007 : Nonempty TopologyByExample.KhalimskyLine := condition462
  have _h1008 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact652 («conditional_rule.product-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

private theorem condition464 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) := by
  have h1012 : Nonempty TopologyByExample.KhalimskyLine := condition462
  let : Nonempty TopologyByExample.KhalimskyLine := h1012
  have h1013 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  let : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := h1013
  have h1011 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)) := inferInstance
  exact h1011

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : ¬(T0Space (sp4)) :=
  have _h1010 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1014 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic93 _ _ _ fact463 («conditional_rule.product-t0» (X := (TopologyByExample.IntegerBroom))
    (Y := ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(T1Space (sp4)) :=
  have _h1017 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1018 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : ¬(T2Space (sp4)) :=
  have _h1021 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1022 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact550 («conditional_rule.product-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : ¬(T25Space (sp4)) :=
  have _h1025 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1026 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact554 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  have _h1029 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1030 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact537 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : ¬(RegularSpace (sp4)) :=
  have _h1033 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1034 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact526 («conditional_rule.product-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : ¬(CompletelyRegularSpace (sp4)) :=
  have _h1037 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1038 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact527 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

private theorem fact472 : ¬(NormalSpace ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))) :=
  have _h1042 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared03.fact528 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : ¬(NormalSpace (sp4)) :=
  have _h1044 : Nonempty TopologyByExample.IntegerBroom := condition107
  propLogic28 _ _ fact472 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : ¬(CompletelyNormalSpace (sp4)) :=
  have _h1047 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic28 _ _ Shared02.fact524 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(PerfectlyNormalSpace (sp4)) :=
  have _h1050 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic28 _ _ Shared02.fact546 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

private theorem fact476 : PreconnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) :=
  propLogic49 _ _ _ Shared03.fact524 Shared03.fact616 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : PreconnectedSpace (sp4) :=
  propLogic49 _ _ _ Shared02.fact530 fact476 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

private theorem fact478 : TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) :=
  propLogic49 _ _ _ Shared03.fact546 Shared03.fact644 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic49 _ _ _ Shared02.fact529 fact478 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

private theorem fact480 : Countable ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) :=
  propLogic49 _ _ _ Shared03.fact525 Shared03.fact588 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

private theorem fact481 : Countable (sp4) :=
  propLogic49 _ _ _ Shared02.fact515 fact480 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : ¬(DiscreteTopology (sp4)) :=
  have _h1067 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic28 _ _ Shared02.fact535 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

private theorem fact483 : ¬(Subsingleton (sp4)) :=
  propLogic1 _ _ fact482 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : ¬(TopologyByExample.ArcConnectedSpace (sp4)) :=
  propLogic12 _ _ _ fact481 fact483 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : ¬(LocallyConnectedSpace (sp4)) :=
  have _h1072 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1073 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(LocallyPathConnectedSpace (sp4)) :=
  have _h1076 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1077 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic0 _ _ fact486 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp4)))

private theorem fact488 : ¬(DiscreteTopology ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) :=
  have _h1084 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared03.fact538 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

private theorem fact489 : ¬(Subsingleton ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))) :=
  propLogic1 _ _ fact488 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  propLogic194 _ _ _ Shared02.fact517 fact489
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact490 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

private theorem fact492 : TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) :=
  propLogic49 _ _ _ Shared03.fact526 Shared03.fact650 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.KhalimskyLine))
    (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : TopologyByExample.StronglyConnectedSpace (sp4) :=
  propLogic49 _ _ _ Shared02.fact536 fact492 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.IntegerBroom))
    (Y := ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  have _h1095 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1096 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact552 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : ¬(TotallyDisconnectedSpace (sp4)) :=
  have _h1099 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1100 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact551 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(TotallySeparatedSpace (sp4)) :=
  have _h1103 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1104 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact553 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(ZeroDimensionalSpace (sp4)) :=
  have _h1107 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1108 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact555 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  have _h1111 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1112 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact547 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  have _h1115 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1116 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact543 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  have _h1119 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1120 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic68 _ _ _ Shared02.fact523 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

private theorem fact501 : ¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) :=
  have _h1124 : Nonempty TopologyByExample.KhalimskyLine := condition462
  propLogic28 _ _ Shared03.fact618 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(TopologyByExample.CountablyMetacompactSpace (sp4)) :=
  have _h1126 : Nonempty TopologyByExample.IntegerBroom := condition107
  propLogic28 _ _ fact501 («conditional_rule.product-countably-metacompact-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

private theorem fact503 : ¬(CompactSpace ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))) :=
  have _h1130 : Nonempty TopologyByExample.KhalimskyLine := condition462
  have _h1131 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared03.fact522 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(CompactSpace (sp4)) :=
  have _h1133 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1134 : Nonempty ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) := condition464
  propLogic93 _ _ _ fact503 («conditional_rule.product-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

private theorem fact505 : ¬(ParacompactSpace ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) :=
  have _h1138 : Nonempty TopologyByExample.KhalimskyLine := condition462
  propLogic28 _ _ Shared03.fact643 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(ParacompactSpace (sp4)) :=
  have _h1140 : Nonempty TopologyByExample.IntegerBroom := condition107
  propLogic28 _ _ fact505 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(T0Space (sp28)) :=
  have _h1143 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1144 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact652 («conditional_rule.product-t0» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(T1Space (sp28)) :=
  have _h1147 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1148 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(T2Space (sp28)) :=
  have _h1151 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1152 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact550 («conditional_rule.product-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(T25Space (sp28)) :=
  have _h1155 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1156 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact554 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  have _h1159 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1160 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact537 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(RegularSpace (sp28)) :=
  have _h1163 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1164 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact526 («conditional_rule.product-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(CompletelyRegularSpace (sp28)) :=
  have _h1167 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1168 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact527 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

private theorem fact514 : TopologyByExample.UltraconnectedSpace (sp28) :=
  propLogic49 _ _ _ Shared02.fact528 fact382 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : NormalSpace (sp28) :=
  propLogic3 _ _ fact514 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : ¬(CompletelyNormalSpace (sp28)) :=
  have _h1175 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared02.fact524 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(PerfectlyNormalSpace (sp28)) :=
  have _h1178 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared02.fact546 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : PreconnectedSpace (sp28) :=
  propLogic49 _ _ _ Shared02.fact530 Shared03.fact616 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic49 _ _ _ Shared02.fact529 Shared03.fact644 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : Countable (sp28) :=
  propLogic49 _ _ _ Shared02.fact515 Shared03.fact588 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : ¬(DiscreteTopology (sp28)) :=
  have _h1189 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared02.fact535 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(Subsingleton (sp28)) :=
  propLogic1 _ _ fact521 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic12 _ _ _ fact520 fact522 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : ¬(LocallyConnectedSpace (sp28)) :=
  have _h1194 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1195 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(LocallyPathConnectedSpace (sp28)) :=
  have _h1198 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1199 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic0 _ _ fact525 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic194 _ _ _ Shared02.fact517 Shared03.fact651
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic1 _ _ fact527 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : TopologyByExample.StronglyConnectedSpace (sp28) :=
  propLogic49 _ _ _ Shared02.fact536 Shared03.fact650 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.IntegerBroom))
    (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  have _h1210 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1211 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact552 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : ¬(TotallyDisconnectedSpace (sp28)) :=
  have _h1214 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1215 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact551 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : ¬(TotallySeparatedSpace (sp28)) :=
  have _h1218 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1219 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact553 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(ZeroDimensionalSpace (sp28)) :=
  have _h1222 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1223 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact555 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  have _h1226 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1227 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact547 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  have _h1230 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1231 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact543 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  have _h1234 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1235 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact523 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(TopologyByExample.CountablyMetacompactSpace (sp28)) :=
  have _h1238 : Nonempty TopologyByExample.IntegerBroom := condition107
  propLogic28 _ _ Shared03.fact618 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(CompactSpace (sp28)) :=
  have _h1241 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h1242 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact594 («conditional_rule.product-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(ParacompactSpace (sp28)) :=
  have _h1245 : Nonempty TopologyByExample.IntegerBroom := condition107
  propLogic28 _ _ Shared03.fact643 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

private theorem condition540 : Nonempty TopologyByExample.HewittCondensedComb := by
  have h1248 : Nonempty TopologyByExample.HewittCondensedComb := inferInstance
  exact h1248

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(T0Space (sp24)) :=
  have _h1249 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1250 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact652 («conditional_rule.product-t0» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(T1Space (sp24)) :=
  have _h1253 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1254 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact654 («conditional_rule.product-t1» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(T2Space (sp24)) :=
  have _h1257 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1258 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact655 («conditional_rule.product-t2» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(T25Space (sp24)) :=
  have _h1261 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1262 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact664 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  have _h1265 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1266 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared03.fact743 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : ¬(RegularSpace (sp24)) :=
  have _h1269 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1270 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact647 («conditional_rule.product-regular» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : ¬(CompletelyRegularSpace (sp24)) :=
  have _h1273 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1274 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared03.fact744 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(NormalSpace (sp24)) :=
  have _h1277 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared03.fact727 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(CompletelyNormalSpace (sp24)) :=
  have _h1280 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared01.fact260 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(PerfectlyNormalSpace (sp24)) :=
  have _h1283 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared01.fact270 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : PreconnectedSpace (sp24) :=
  propLogic49 _ _ _ Shared01.fact261 Shared03.fact616 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic49 _ _ _ Shared01.fact240 Shared03.fact644 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : TopologyByExample.ArcConnectedSpace (sp24) :=
  propLogic130 _ _ _ _ fact382 Shared01.fact241 Shared01.fact266
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(LocallyConnectedSpace (sp24)) :=
  have _h1292 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1293 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared03.fact723 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : ¬(LocallyPathConnectedSpace (sp24)) :=
  have _h1296 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1297 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared03.fact724 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic0 _ _ fact555 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  propLogic194 _ _ _ Shared03.fact742 Shared03.fact651
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact557 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : TopologyByExample.StronglyConnectedSpace (sp24) :=
  propLogic49 _ _ _ Shared03.fact720 Shared03.fact650 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  have _h1308 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1309 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact266 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : ¬(TotallyDisconnectedSpace (sp24)) :=
  have _h1312 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1313 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact272 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(TotallySeparatedSpace (sp24)) :=
  have _h1316 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1317 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact273 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(ZeroDimensionalSpace (sp24)) :=
  have _h1320 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1321 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact275 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  have _h1324 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1325 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact271 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(DiscreteTopology (sp24)) :=
  have _h1328 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared01.fact263 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  have _h1331 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1332 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact252 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  have _h1335 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1336 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact253 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(TopologyByExample.CountablyMetacompactSpace (sp24)) :=
  have _h1339 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  propLogic28 _ _ Shared03.fact618 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(CompactSpace (sp24)) :=
  have _h1342 : Nonempty TopologyByExample.HewittCondensedComb := condition540
  have _h1343 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact250 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(ParacompactSpace (sp24)) :=
  have _h1346 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared01.fact269 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(T0Space (sp32)) :=
  have _h1349 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1350 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact652 («conditional_rule.product-t0» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(T1Space (sp32)) :=
  have _h1353 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1354 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact654 («conditional_rule.product-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(T2Space (sp32)) :=
  have _h1357 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1358 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact655 («conditional_rule.product-t2» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(T25Space (sp32)) :=
  have _h1361 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1362 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact483 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  have _h1365 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1366 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact484 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(RegularSpace (sp32)) :=
  have _h1369 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1370 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact807 («conditional_rule.product-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(CompletelyRegularSpace (sp32)) :=
  have _h1373 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1374 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact808 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(NormalSpace (sp32)) :=
  have _h1377 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared02.fact809 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(CompletelyNormalSpace (sp32)) :=
  have _h1380 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared02.fact810 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(PerfectlyNormalSpace (sp32)) :=
  have _h1383 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared01.fact492 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : PreconnectedSpace (sp32) :=
  propLogic49 _ _ _ Shared02.fact820 Shared03.fact616 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KirchSpace)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  have _h1388 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1389 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact491 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic0 _ _ fact582 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : LocallyConnectedSpace (sp32) :=
  propLogic49 _ _ _ Shared02.fact826 Shared03.fact632 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.KirchSpace)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(LocallyPathConnectedSpace (sp32)) :=
  have _h1396 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1397 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact828 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic0 _ _ fact585 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  propLogic194 _ _ _ Shared02.fact822 Shared03.fact651
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact587 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : TopologyByExample.StronglyConnectedSpace (sp32) :=
  propLogic49 _ _ _ Shared01.fact494 Shared03.fact650 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.KirchSpace)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  have _h1408 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1409 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact660 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(TotallyDisconnectedSpace (sp32)) :=
  have _h1412 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1413 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact496 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TotallySeparatedSpace (sp32)) :=
  have _h1416 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1417 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact497 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : ¬(ZeroDimensionalSpace (sp32)) :=
  have _h1420 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1421 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact498 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  have _h1424 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1425 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact836 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(DiscreteTopology (sp32)) :=
  have _h1428 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared02.fact823 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  have _h1431 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1432 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact472 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  have _h1435 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1436 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact473 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : ¬(TopologyByExample.CountablyMetacompactSpace (sp32)) :=
  have _h1439 : Nonempty TopologyByExample.KirchSpace := condition168
  propLogic28 _ _ Shared03.fact618 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : ¬(CompactSpace (sp32)) :=
  have _h1442 : Nonempty TopologyByExample.KirchSpace := condition168
  have _h1443 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared01.fact471 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : ¬(ParacompactSpace (sp32)) :=
  have _h1446 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared01.fact490 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : ¬(T0Space (sp69)) :=
  propLogic23 _ _ Shared03.fact710 («conditional_rule.closed-extension-t0» (X := (ℕ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(T1Space (sp69)) :=
  have _h1451 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(T2Space (sp69)) :=
  have _h1454 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(T25Space (sp69)) :=
  propLogic1 _ _ fact603 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  propLogic0 _ _ fact604 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(RegularSpace (sp69)) :=
  have _h1461 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : ¬(CompletelyRegularSpace (sp69)) :=
  propLogic0 _ _ fact606 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : PreirreducibleSpace (sp69) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : TopologyByExample.StronglyConnectedSpace (sp69) :=
  propLogic4 _ _ fact608 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp69)))

private theorem fact610 : ¬(TopologyByExample.UltraconnectedSpace (ℕ × WithTopology Bool ⊤)) :=
  have _h1472 : Nonempty ℕ := condition293
  have _h1473 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic76 _ _ _ Shared02.fact278 («conditional_rule.product-ultraconnected» (X := (ℕ)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(TopologyByExample.UltraconnectedSpace (sp69)) :=
  propLogic23 _ _ fact610 («conditional_rule.closed-extension-ultraconnected» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(NormalSpace (sp69)) :=
  propLogic8 _ _ _ fact609 fact611 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(PreirreducibleSpace (ℕ × WithTopology Bool ⊤)) :=
  have _h1481 : Nonempty ℕ := condition293
  have _h1482 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic76 _ _ _ Shared02.fact263 («conditional_rule.product-hyperconnected» (X := (ℕ)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : ¬(TopologyByExample.HereditarilyConnectedSpace (ℕ × WithTopology Bool
    ⊤)) :=
  propLogic0 _ _ fact613 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp69)) :=
  propLogic23 _ _ fact614 («conditional_rule.closed-extension-hereditarily-connected» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(CompletelyNormalSpace (sp69)) :=
  propLogic2 _ _ _ fact608 fact615 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(PerfectlyNormalSpace (sp69)) :=
  have _h1488 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := (ℕ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : TopologyByExample.PathPreconnectedSpace (sp69) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : PreconnectedSpace (sp69) :=
  propLogic3 _ _ fact618 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(TopologyByExample.ArcConnectedSpace (sp69)) :=
  have _h1495 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : LocallyPathConnectedSpace (sp69) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X := (ℕ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : LocallyConnectedSpace (sp69) :=
  propLogic3 _ _ fact621 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp69)) :=
  have _h1502 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : ¬(Finite (ℕ × WithTopology Bool ⊤)) :=
  have _h1507 : Nonempty ℕ := condition293
  have _h1508 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic76 _ _ _ Shared03.fact670 («conditional_rule.product-finite» (X := (ℕ)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(Finite (sp69)) :=
  propLogic23 _ _ fact624 («conditional_rule.closed-extension-finite» (X := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  propLogic196 _ _ _ fact601 fact625 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X := (sp69)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic62 _ _ Shared03.fact713 («conditional_rule.closed-extension-dispersion-point» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic1 _ _ fact602 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : ¬(TotallyDisconnectedSpace (sp69)) :=
  have _h1517 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(TotallySeparatedSpace (sp69)) :=
  have _h1520 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X := (ℕ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(ZeroDimensionalSpace (sp69)) :=
  have _h1523 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X := (ℕ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  propLogic23 _ _ Shared03.fact706 («conditional_rule.closed-extension-scattered» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(DiscreteTopology (sp69)) :=
  propLogic0 _ _ fact631 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic0 _ _ fact603 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp69)))

private theorem fact635 : Countable (sp69) :=
  propLogic26 _ _ Shared03.fact667 («conditional_rule.closed-extension-countable» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic8 _ _ _ fact635 fact632 (fun _ _ ↦
    «conditional_rule.completely-metrizable-countable-implies-scattered» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : TopologyByExample.HasIsolatedPoint (sp69) :=
  propLogic25 _ («conditional_rule.closed-extension-isolated-point» (X := (ℕ × WithTopology Bool
    ⊤)))

private theorem fact638 : ¬ IsMeagre (Set.univ : Set (sp69)) :=
  propLogic4 _ _ fact637 (fun _ ↦ «conditional_rule.isolated-point-implies-second-category» (X :=
    (sp69)))

private theorem fact639 : ¬(CountablyCompactSpace (ℕ × WithTopology Bool ⊤)) :=
  have _h1542 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic32 _ _ Shared02.fact256 («conditional_rule.product-countably-compact-first-factor» (X :=
    (ℕ)) (Y := (WithTopology Bool ⊤)))

private theorem fact640 : ¬(CountablyCompactSpace (sp69)) :=
  propLogic23 _ _ fact639 («conditional_rule.closed-extension-countably-compact» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(TopologyByExample.CountablyMetacompactSpace (sp69)) :=
  propLogic75 _ _ _ _ fact638 fact608 fact640 (fun h1 _ _ ↦
    «conditional_rule.nonmeagre-hyperconnected-countably-metacompact-implies-countably-compact» (X
    := (sp69)) (h1 := h1))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(CompactSpace (sp69)) :=
  propLogic23 _ _ Shared03.fact673 («conditional_rule.closed-extension-compact» (X := (ℕ ×
    WithTopology Bool ⊤)))

private theorem fact643 : ¬(TopologyByExample.CountablyParacompactSpace (sp69)) :=
  propLogic39 _ _ _ fact608 fact640 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(ParacompactSpace (sp69)) :=
  propLogic1 _ _ fact643 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition645 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h1554 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h1554
  have h1553 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h1554
    exact (inferInstance))
  exact h1553

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(T0Space (sp48)) :=
  have _h1555 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1556 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X := (WithTopology (ℝ) ⊤)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(T1Space (sp48)) :=
  have _h1559 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1560 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X := (WithTopology (ℝ) ⊤)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(T2Space (sp48)) :=
  have _h1563 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1564 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X := (WithTopology (ℝ) ⊤)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(T25Space (sp48)) :=
  have _h1567 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1568 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X := (WithTopology (ℝ)
    ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  have _h1571 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1572 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(RegularSpace (sp48)) :=
  have _h1575 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1576 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact647 («conditional_rule.product-regular» (X := (WithTopology (ℝ)
    ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : ¬(CompletelyRegularSpace (sp48)) :=
  have _h1579 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1580 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact611 («conditional_rule.product-completely-regular» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : NormalSpace (sp48) :=
  have _h1583 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic45 _ _ _ Shared02.fact875 Shared03.fact640
    («conditional_rule.product-indiscrete-left-normal» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : CompletelyNormalSpace (sp48) :=
  have _h1586 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic43 _ _ _ Shared02.fact875 Shared03.fact604
    («conditional_rule.product-indiscrete-left-completely-normal» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(PerfectlyNormalSpace (sp48)) :=
  have _h1589 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ Shared03.fact646 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : PreconnectedSpace (sp48) :=
  propLogic49 _ _ _ Shared00.fact439 Shared03.fact616 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic49 _ _ _ Shared00.fact452 Shared03.fact644 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : TopologyByExample.ArcConnectedSpace (sp48) :=
  propLogic130 _ _ _ _ fact382 Shared02.fact871 Shared02.fact878
    («conditional_rule.product-arc-connected-ultraconnected» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : LocallyConnectedSpace (sp48) :=
  propLogic49 _ _ _ Shared02.fact1143 Shared03.fact632 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : LocallyPathConnectedSpace (sp48) :=
  propLogic49 _ _ _ Shared02.fact874 Shared03.fact633 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : TopologyByExample.LocallyArcConnectedSpace (sp48) :=
  propLogic233 _ _ _ _ Shared03.fact633 Shared02.fact875 Shared00.fact427
    («conditional_rule.product-large-indiscrete-locally-path-connected» (X := (WithTopology (ℝ) ⊤))
    (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic194 _ _ _ Shared02.fact876 Shared03.fact651
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology (ℝ) ⊤)) (Y
    := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact662 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : TopologyByExample.StronglyConnectedSpace (sp48) :=
  propLogic49 _ _ _ Shared02.fact1139 Shared03.fact650 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  have _h1610 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1611 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(TotallyDisconnectedSpace (sp48)) :=
  have _h1614 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1615 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(TotallySeparatedSpace (sp48)) :=
  have _h1618 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1619 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(ZeroDimensionalSpace (sp48)) :=
  have _h1622 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1623 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact666 («conditional_rule.product-zero-dimensional» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  have _h1626 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1627 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X := (WithTopology (ℝ)
    ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(DiscreteTopology (sp48)) :=
  have _h1630 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic28 _ _ Shared02.fact877 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  have _h1633 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1634 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X := (WithTopology (ℝ)
    ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  have _h1637 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1638 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic68 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : ¬(TopologyByExample.CountablyMetacompactSpace (sp48)) :=
  have _h1641 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ Shared03.fact618 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : ¬(CompactSpace (sp48)) :=
  have _h1644 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h1645 : Nonempty (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) := condition13
  propLogic93 _ _ _ Shared03.fact594 («conditional_rule.product-compact» (X := (WithTopology (ℝ)
    ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(ParacompactSpace (sp48)) :=
  have _h1648 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ Shared03.fact643 («conditional_rule.product-paracompact-second-factor» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : T0Space (sp39) :=
  propLogic137 _ _ _ Shared01.fact598 Shared03.fact606 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(T1Space (sp39)) :=
  propLogic68 _ _ _ Shared01.fact600 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(T2Space (sp39)) :=
  propLogic68 _ _ _ Shared01.fact601 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : ¬(T25Space (sp39)) :=
  propLogic68 _ _ _ Shared01.fact605 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact590 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(RegularSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact596 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact581 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : NormalSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
  propLogic3 _ _ Shared01.fact578 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : NormalSpace (sp39) :=
  propLogic137 _ _ _ fact683 Shared03.fact639 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact577 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact592 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition687 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := by
  have h1673 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.nonempty
  exact h1673

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(PreconnectedSpace (sp39)) :=
  have _h1674 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1675 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  have _h1678 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1679 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact689 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : LocallyConnectedSpace (sp39) :=
  propLogic137 _ _ _ Shared01.fact574 Shared03.fact629 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact575 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic0 _ _ Shared01.fact575 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic68 _ _ _ fact693 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic0 _ _ fact688 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic8 _ _ _ fact691 fact689 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  have _h1696 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1697 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact603 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact602 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact604 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact587 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : TopologyByExample.ScatteredSpace (sp39) :=
  propLogic137 _ _ _ Shared01.fact597 Shared01.fact983 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(DiscreteTopology (sp39)) :=
  propLogic68 _ _ _ Shared01.fact588 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact593 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact576 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(TopologyByExample.CountablyMetacompactSpace (sp39)) :=
  propLogic93 _ _ _ Shared03.fact617 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(CompactSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact573 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(ParacompactSpace (sp39)) :=
  propLogic68 _ _ _ Shared01.fact594 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : T0Space (sp38) :=
  propLogic49 _ _ _ Shared01.fact598 Shared03.fact606 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))
    (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(T1Space (sp38)) :=
  have _h1724 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1725 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact600 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(T2Space (sp38)) :=
  have _h1728 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1729 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact601 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(T25Space (sp38)) :=
  have _h1732 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1733 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact605 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  have _h1736 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1737 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact590 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(RegularSpace (sp38)) :=
  have _h1740 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1741 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact596 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(CompletelyRegularSpace (sp38)) :=
  have _h1744 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1745 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact581 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : TopologyByExample.UltraconnectedSpace (sp38) :=
  propLogic49 _ _ _ Shared01.fact578 Shared03.fact612 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : NormalSpace (sp38) :=
  propLogic3 _ _ fact716 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(CompletelyNormalSpace (sp38)) :=
  have _h1752 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic28 _ _ Shared01.fact577 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(PerfectlyNormalSpace (sp38)) :=
  have _h1755 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic28 _ _ Shared01.fact592 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : PreconnectedSpace (sp38) :=
  propLogic49 _ _ _ Shared01.fact583 Shared03.fact614 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : TopologyByExample.PathPreconnectedSpace (sp38) :=
  propLogic49 _ _ _ Shared01.fact582 Shared03.fact613 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : TopologyByExample.ScatteredSpace (sp38) :=
  propLogic49 _ _ _ Shared01.fact597 Shared01.fact983 (fun _ _ ↦
    «conditional_rule.product-scattered.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : ¬(DiscreteTopology (sp38)) :=
  have _h1766 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic28 _ _ Shared01.fact588 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

private theorem fact724 : ¬(Subsingleton (sp38)) :=
  propLogic1 _ _ fact723 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic8 _ _ _ fact722 fact724 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : LocallyConnectedSpace (sp38) :=
  propLogic49 _ _ _ Shared01.fact574 Shared03.fact629 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(LocallyPathConnectedSpace (sp38)) :=
  have _h1773 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1774 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact575 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact727 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic194 _ _ _ Shared01.fact589 Shared03.fact607
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact729 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : TopologyByExample.StronglyConnectedSpace (sp38) :=
  propLogic49 _ _ _ Shared01.fact579 Shared03.fact649 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp38)) :=
  have _h1785 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1786 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact603 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : ¬(TotallyDisconnectedSpace (sp38)) :=
  have _h1789 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1790 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact602 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(TotallySeparatedSpace (sp38)) :=
  have _h1793 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1794 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact604 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(ZeroDimensionalSpace (sp38)) :=
  have _h1797 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1798 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact587 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  have _h1801 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1802 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact593 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  have _h1805 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1806 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact576 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(TopologyByExample.CountablyMetacompactSpace (sp38)) :=
  have _h1809 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic28 _ _ Shared03.fact617 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(CompactSpace (sp38)) :=
  have _h1812 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h1813 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic68 _ _ _ Shared01.fact573 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(ParacompactSpace (sp38)) :=
  have _h1816 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition11
  propLogic28 _ _ Shared01.fact594 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : T0Space (sp57) :=
  propLogic137 _ _ _ Shared03.fact1152 Shared01.fact657 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : T1Space (sp57) :=
  propLogic137 _ _ _ Shared03.fact1165 Shared02.fact382 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : T2Space (sp57) :=
  propLogic137 _ _ _ Shared03.fact1141 Shared02.fact381 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : T25Space (sp57) :=
  propLogic137 _ _ _ Shared03.fact1173 Shared00.fact270 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : TopologyByExample.FunctionallyHausdorffSpace (sp57) :=
  propLogic137 _ _ _ Shared03.fact1153 Shared00.fact254
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : RegularSpace (sp57) :=
  propLogic137 _ _ _ Shared03.fact1143 Shared00.fact266 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : CompletelyRegularSpace (sp57) :=
  propLogic137 _ _ _ Shared03.fact1144 Shared00.fact243 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : NormalSpace (sp57) :=
  propLogic137 _ _ _ Shared03.fact1157 Shared00.fact260 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : ¬(CompletelyNormalSpace (sp57)) :=
  propLogic93 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(PerfectlyNormalSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(PreconnectedSpace (sp57)) :=
  have _h1839 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h1840 : Nonempty TopologyByExample.ContinuumCube := condition411
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : ¬(TopologyByExample.PathPreconnectedSpace (sp57)) :=
  have _h1843 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h1844 : Nonempty TopologyByExample.ContinuumCube := condition411
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.OmegaOne)) (Y
    := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(TopologyByExample.ArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact752 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(LocallyConnectedSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(LocallyPathConnectedSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact561 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic0 _ _ fact751 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic12 _ _ _ fact742 fact758 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(TopologyByExample.StronglyConnectedSpace (sp57)) :=
  have _h1861 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h1862 : Nonempty TopologyByExample.ContinuumCube := condition411
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.OmegaOne))
    (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(TotallyDisconnectedSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : ¬(TotallySeparatedSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(ZeroDimensionalSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  propLogic93 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(DiscreteTopology (sp57)) :=
  propLogic93 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : TopologyByExample.CountablyMetacompactSpace (sp57) :=
  propLogic137 _ _ _ Shared03.fact1149 Shared00.fact248
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(CompactSpace (sp57)) :=
  propLogic68 _ _ _ Shared03.fact1159 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(ParacompactSpace (sp57)) :=
  propLogic68 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : T0Space TopologyByExample.OmegaOneTailComb :=
    TopologyByExample.OmegaOneTailComb.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : T0Space (sp41) :=
  propLogic178 _ _ fact771 fact771 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : TopologyByExample.UltraconnectedSpace TopologyByExample.OmegaOneTailComb
    := TopologyByExample.OmegaOneTailComb.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : ¬(CompactSpace TopologyByExample.OmegaOneTailComb) :=
    TopologyByExample.OmegaOneTailComb.not_compactSpace

private theorem fact775 : ¬(TopologyByExample.HasClosedPoint TopologyByExample.OmegaOneTailComb) :=
  propLogic7 _ _ _ fact773 fact774 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition776 : Nonempty TopologyByExample.OmegaOneTailComb := by
  have h1890 : Nonempty TopologyByExample.OmegaOneTailComb :=
    TopologyByExample.OmegaOneTailComb.nonempty
  exact h1890

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : ¬(T1Space TopologyByExample.OmegaOneTailComb) :=
  have _h1891 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic1 _ _ fact775 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : ¬(T1Space (sp41)) :=
  propLogic179 _ _ fact777 («conditional_rule.sum-t1» (X := (TopologyByExample.OmegaOneTailComb))
    (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(T2Space TopologyByExample.OmegaOneTailComb) :=
  propLogic1 _ _ fact777 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(T2Space (sp41)) :=
  propLogic179 _ _ fact779 («conditional_rule.sum-t2» (X := (TopologyByExample.OmegaOneTailComb))
    (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ¬(T25Space TopologyByExample.OmegaOneTailComb) :=
  propLogic1 _ _ fact779 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : ¬(T25Space (sp41)) :=
  propLogic179 _ _ fact781 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailComb :=
  propLogic3 _ _ fact773 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.OmegaOneTailComb)
    := TopologyByExample.OmegaOneTailComb.not_biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ¬(Subsingleton TopologyByExample.OmegaOneTailComb) :=
  propLogic1 _ _ fact784 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailComb) :=
  propLogic12 _ _ _ fact783 fact785 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic179 _ _ fact786 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

private theorem fact788 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailComb) :=
  propLogic1 _ _ fact774 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailComb)))

private theorem fact789 : ¬(R0Space TopologyByExample.OmegaOneTailComb) :=
  propLogic7 _ _ _ fact773 fact788 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(RegularSpace TopologyByExample.OmegaOneTailComb) :=
  propLogic1 _ _ fact789 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : ¬(RegularSpace (sp41)) :=
  propLogic179 _ _ fact790 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailComb) :=
  propLogic2 _ _ _ fact783 fact788 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : ¬(CompletelyRegularSpace (sp41)) :=
  propLogic179 _ _ fact792 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : CompletelyNormalSpace TopologyByExample.OmegaOneTailComb :=
    TopologyByExample.OmegaOneTailComb.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : NormalSpace TopologyByExample.OmegaOneTailComb :=
  propLogic4 _ _ fact794 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : NormalSpace (sp41) :=
  propLogic178 _ _ fact795 fact795 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : CompletelyNormalSpace (sp41) :=
  propLogic178 _ _ fact794 fact794 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailComb) :=
  propLogic0 _ _ fact789 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic179 _ _ fact798 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : ¬(PreconnectedSpace (sp41)) :=
  have _h1933 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  have _h1934 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOneTailComb))
    (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  have _h1937 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  have _h1938 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic0 _ _ fact801 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(LocallyConnectedSpace TopologyByExample.OmegaOneTailComb) :=
    TopologyByExample.OmegaOneTailComb.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(LocallyConnectedSpace (sp41)) :=
  propLogic179 _ _ fact803 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(LocallyPathConnectedSpace TopologyByExample.OmegaOneTailComb) :=
  propLogic1 _ _ fact803 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic179 _ _ fact805 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailComb) :=
  propLogic0 _ _ fact805 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic179 _ _ fact807 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic0 _ _ fact800 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic1 _ _ fact809 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  have _h1957 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  have _h1958 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailComb :=
  propLogic3 _ _ fact773 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailComb) :=
  propLogic48 _ _ _ fact812 fact785 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic179 _ _ fact813 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(TotallyDisconnectedSpace TopologyByExample.OmegaOneTailComb) :=
  propLogic1 _ _ fact777 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic179 _ _ fact815 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailComb) :=
  propLogic1 _ _ fact786 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic179 _ _ fact817 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailComb) :=
  propLogic1 _ _ fact792 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic179 _ _ fact819 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : TopologyByExample.ArcConnectedSpace TopologyByExample.OmegaOneTailComb
    := TopologyByExample.OmegaOneTailComb.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.OmegaOneTailComb) :=
  propLogic11 _ _ _ fact821 fact785 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic179 _ _ fact822 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailComb) :=
  propLogic0 _ _ fact803 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(DiscreteTopology (sp41)) :=
  propLogic179 _ _ fact824 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : CountablyCompactSpace TopologyByExample.OmegaOneTailComb :=
    TopologyByExample.OmegaOneTailComb.countablyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailComb) :=
  propLogic10 _ _ _ fact826 fact774 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.OmegaOneTailComb) :=
  propLogic0 _ _ fact827 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic179 _ _ fact828 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailComb) :=
  propLogic0 _ _ fact828 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic179 _ _ fact830 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailComb :=
  propLogic4 _ _ fact826 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailComb :=
  propLogic3 _ _ fact832 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic178 _ _ fact833 fact833 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(CompactSpace (sp41)) :=
  propLogic179 _ _ fact774 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(ParacompactSpace (sp41)) :=
  propLogic179 _ _ fact827 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailComb)) (Y := (TopologyByExample.OmegaOneTailComb)))

private theorem fact837 : TopologyByExample.HasClosedPoint TopologyByExample.OmegaOne :=
  have _h2008 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic3 _ _ Shared03.fact1165 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point»
    (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : ¬(T0Space (sp53)) :=
  propLogic47 _ _ fact837 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(T1Space (sp53)) :=
  propLogic1 _ _ fact838 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(T2Space (sp53)) :=
  propLogic1 _ _ fact839 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : ¬(T25Space (sp53)) :=
  propLogic1 _ _ fact840 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  propLogic0 _ _ fact841 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : RegularSpace (sp53) :=
  propLogic45 _ _ _ fact837 Shared03.fact1143 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : CompletelyRegularSpace (sp53) :=
  propLogic43 _ _ _ fact837 Shared03.fact1144
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : NormalSpace (sp53) :=
  propLogic45 _ _ _ fact837 Shared03.fact1157 («conditional_rule.indiscrete-loop-blowup-normal» (X
    := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : CompletelyNormalSpace (sp53) :=
  propLogic43 _ _ _ fact837 Shared03.fact1156
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic46 _ _ _ fact837 Shared03.fact1136
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(PreconnectedSpace (sp53)) :=
  propLogic44 _ _ _ fact837 Shared01.fact553 («conditional_rule.indiscrete-loop-blowup-connected»
    (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.OmegaOne) :=
  propLogic8 _ _ _ Shared03.fact1151 Shared01.fact551 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.OmegaOne) :=
  propLogic7 _ _ _ Shared03.fact1141 fact849 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  propLogic46 _ _ _ fact837 fact850 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic44 _ _ _ fact837 fact849 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(LocallyConnectedSpace (sp53)) :=
  propLogic46 _ _ _ fact837 Shared01.fact563
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(LocallyPathConnectedSpace (sp53)) :=
  propLogic46 _ _ _ fact837 Shared01.fact564
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic47 _ _ fact837 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic24 _ _ fact837 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact856 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  propLogic47 _ _ fact837 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  propLogic47 _ _ fact837 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic0 _ _ fact859 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic1 _ _ fact860 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic47 _ _ fact837 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  propLogic0 _ _ fact838 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(DiscreteTopology (sp53)) :=
  propLogic0 _ _ fact853 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic0 _ _ fact847 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic0 _ _ fact865 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : TopologyByExample.CountablyMetacompactSpace (sp53) :=
  propLogic43 _ _ _ fact837 Shared03.fact1149
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(CompactSpace (sp53)) :=
  propLogic44 _ _ _ fact837 Shared03.fact1159 («conditional_rule.indiscrete-loop-blowup-compact» (X
    := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(ParacompactSpace (sp53)) :=
  propLogic46 _ _ _ fact837 Shared03.fact1160
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : T2Space TopologyByExample.Niemytzki := TopologyByExample.Niemytzki.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : T1Space TopologyByExample.Niemytzki :=
  propLogic3 _ _ fact870 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition872 : Nonempty TopologyByExample.Niemytzki := by
  have h2077 : Nonempty TopologyByExample.Niemytzki := inferInstance
  exact h2077

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : TopologyByExample.HasClosedPoint TopologyByExample.Niemytzki :=
  have _h2078 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic3 _ _ fact871 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : T0Space TopologyByExample.Niemytzki :=
  propLogic3 _ _ fact871 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : T0Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact570 fact874
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : T1Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact551 fact871
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : T2Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact548 fact870
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : CompletelyRegularSpace TopologyByExample.Niemytzki :=
    TopologyByExample.Niemytzki.completelyRegularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : RegularSpace TopologyByExample.Niemytzki :=
  propLogic4 _ _ fact878 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : T25Space TopologyByExample.Niemytzki :=
  propLogic36 _ _ _ fact874 fact879 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : T25Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact573 fact880
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.Niemytzki
    :=
  propLogic6 _ _ _ fact878 fact874 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : TopologyByExample.FunctionallyHausdorffSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact559 fact882
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : RegularSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact566 fact879
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : CompletelyRegularSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact553 fact878
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : TopologicalSpace.SeparableSpace TopologyByExample.Niemytzki :=
    TopologyByExample.Niemytzki.separableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : ∃ s : Set TopologyByExample.Niemytzki, IsClosed s ∧ IsDiscrete s ∧
    Cardinal.continuum ≤ Cardinal.mk s :=
    TopologyByExample.Niemytzki.exists_closed_discrete_continuum_le

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : ¬(NormalSpace TopologyByExample.Niemytzki) :=
  propLogic102 _ _ _ fact886 fact887 (fun _ h2 ↦ «conditional_rule.jones-lemma-implies-not-normal»
    (X := (TopologyByExample.Niemytzki)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : ¬(NormalSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact873 fact888 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(CompletelyNormalSpace TopologyByExample.Niemytzki) :=
  propLogic0 _ _ fact888 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(CompletelyNormalSpace (sp12)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact873 fact890
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.Niemytzki)))

private theorem fact892 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.Niemytzki) :=
  propLogic102 _ _ _ fact886 fact887 (fun _ h2 ↦
    «conditional_rule.jones-lemma-implies-not-countably-paracompact» (X :=
    (TopologyByExample.Niemytzki)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : ¬(PerfectlyNormalSpace TopologyByExample.Niemytzki) :=
  propLogic1 _ _ fact892 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact873 fact893 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : TopologyByExample.PathPreconnectedSpace TopologyByExample.Niemytzki :=
    TopologyByExample.Niemytzki.pathPreconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : PreconnectedSpace TopologyByExample.Niemytzki :=
  propLogic3 _ _ fact895 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : PreconnectedSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact554 fact896
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : ¬(TopologyByExample.PathPreconnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(LocallyConnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : TopologyByExample.LocallyArcConnectedSpace TopologyByExample.Niemytzki
    := TopologyByExample.Niemytzki.locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : LocallyPathConnectedSpace TopologyByExample.Niemytzki :=
  propLogic4 _ _ fact903 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : ¬(WeaklyLocallyCompactSpace TopologyByExample.Niemytzki) :=
    TopologyByExample.Niemytzki.not_weaklyLocallyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : ¬(DiscreteTopology TopologyByExample.Niemytzki) :=
  propLogic0 _ _ fact905 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.Niemytzki) :=
  propLogic10 _ _ _ fact904 fact906 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact873 fact907
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  propLogic12 _ _ _ fact876 fact908 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic12 _ _ _ fact876 fact908 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact571
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact572
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact575
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact568
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(DiscreteTopology (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.Niemytzki) :=
  propLogic0 _ _ fact893 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact873 fact917 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact543
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : TopologyByExample.CountablyMetacompactSpace TopologyByExample.Niemytzki
    := TopologyByExample.Niemytzki.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact556 fact920
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(CompactSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 fact873 Shared00.fact542
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(ParacompactSpace TopologyByExample.Niemytzki) :=
  propLogic1 _ _ fact892 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(ParacompactSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact873 fact923 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : ¬(T0Space (sp51)) :=
  propLogic47 _ _ fact873 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : ¬(T0Space (sp7)) :=
  propLogic97 _ _ _ fact925 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : ¬(T1Space (sp51)) :=
  propLogic1 _ _ fact925 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : ¬(T1Space (sp7)) :=
  propLogic97 _ _ _ fact927 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : LocallyPathConnectedSpace (sp51) :=
  propLogic45 _ _ _ fact873 fact904
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic47 _ _ fact873 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : ¬(T2Space (sp51)) :=
  propLogic10 _ _ _ fact929 fact930 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(T2Space (sp7)) :=
  propLogic97 _ _ _ fact931 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(T25Space (sp51)) :=
  propLogic1 _ _ fact931 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(T25Space (sp7)) :=
  propLogic97 _ _ _ fact933 («conditional_rule.sum-urysohn» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp51)) :=
  propLogic0 _ _ fact933 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic97 _ _ _ fact935 («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : RegularSpace (sp51) :=
  propLogic45 _ _ _ fact873 fact879 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : RegularSpace (sp7) :=
  propLogic138 _ _ _ Shared02.fact506 fact937 («conditional_rule.sum-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : CompletelyRegularSpace (sp51) :=
  propLogic43 _ _ _ fact873 fact878 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : CompletelyRegularSpace (sp7) :=
  propLogic138 _ _ _ Shared02.fact488 fact939 («conditional_rule.sum-completely-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : ¬(NormalSpace (sp51)) :=
  propLogic46 _ _ _ fact873 fact888 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : ¬(NormalSpace (sp7)) :=
  propLogic97 _ _ _ fact941 («conditional_rule.sum-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : ¬(CompletelyNormalSpace (sp51)) :=
  propLogic44 _ _ _ fact873 fact890 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(CompletelyNormalSpace (sp7)) :=
  propLogic97 _ _ _ fact943 («conditional_rule.sum-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : ¬(PerfectlyNormalSpace (sp51)) :=
  propLogic46 _ _ _ fact873 fact893 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic97 _ _ _ fact945 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition947 : Nonempty (sp51) := by
  have h2213 : Nonempty (sp51) := inferInstance
  exact h2213

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(PreconnectedSpace (sp7)) :=
  have _h2212 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition264
  have _h2214 : Nonempty (sp51) := condition947
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(TopologyByExample.PathPreconnectedSpace (sp7)) :=
  have _h2217 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition264
  have _h2218 : Nonempty (sp51) := condition947
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic0 _ _ fact949 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : LocallyConnectedSpace TopologyByExample.Niemytzki :=
  propLogic3 _ _ fact904 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : LocallyConnectedSpace (sp51) :=
  propLogic45 _ _ _ fact873 fact951 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : LocallyConnectedSpace (sp7) :=
  propLogic138 _ _ _ Shared03.fact417 fact952 («conditional_rule.sum-locally-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(LocallyPathConnectedSpace (sp7)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic97 _ _ _ fact930 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  propLogic0 _ _ fact948 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic8 _ _ _ fact953 fact949 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  have _h2237 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition264
  have _h2238 : Nonempty (sp51) := condition947
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  propLogic47 _ _ fact873 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic97 _ _ _ fact959 («conditional_rule.sum-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(TotallyDisconnectedSpace (sp51)) :=
  propLogic0 _ _ fact959 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic97 _ _ _ fact961 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic1 _ _ fact931 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic97 _ _ _ fact963 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(ZeroDimensionalSpace (sp51)) :=
  propLogic47 _ _ fact873 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic97 _ _ _ fact965 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic0 _ _ fact925 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic97 _ _ _ fact967 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

private theorem fact969 : ¬(WeaklyLocallyCompactSpace (sp51)) :=
  propLogic46 _ _ _ fact873 fact905
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(DiscreteTopology (sp51)) :=
  propLogic0 _ _ fact969 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : ¬(DiscreteTopology (sp7)) :=
  propLogic97 _ _ _ fact970 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic0 _ _ fact945 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic97 _ _ _ fact972 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic0 _ _ fact972 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic97 _ _ _ fact974 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : TopologyByExample.CountablyMetacompactSpace (sp51) :=
  propLogic43 _ _ _ fact873 fact920
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : TopologyByExample.CountablyMetacompactSpace (sp7) :=
  propLogic138 _ _ _ Shared03.fact445 fact976 («conditional_rule.sum-countably-metacompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(CompactSpace TopologyByExample.Niemytzki) :=
  propLogic0 _ _ fact905 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(CompactSpace (sp51)) :=
  propLogic44 _ _ _ fact873 fact978 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : ¬(CompactSpace (sp7)) :=
  propLogic97 _ _ _ fact979 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(ParacompactSpace (sp51)) :=
  propLogic46 _ _ _ fact873 fact923 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(ParacompactSpace (sp7)) :=
  propLogic97 _ _ _ fact981 («conditional_rule.sum-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : T0Space (sp43) :=
  propLogic138 _ _ _ Shared03.fact941 fact874 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : T1Space (sp43) :=
  propLogic138 _ _ _ Shared00.fact657 fact871 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : T2Space (sp43) :=
  propLogic138 _ _ _ Shared01.fact890 fact870 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : T25Space (sp43) :=
  propLogic138 _ _ _ Shared00.fact666 fact880 («conditional_rule.sum-urysohn» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : TopologyByExample.FunctionallyHausdorffSpace (sp43) :=
  propLogic138 _ _ _ Shared00.fact636 fact882 («conditional_rule.sum-functionally-hausdorff» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : RegularSpace (sp43) :=
  propLogic138 _ _ _ Shared02.fact506 fact879 («conditional_rule.sum-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : CompletelyRegularSpace (sp43) :=
  propLogic138 _ _ _ Shared02.fact488 fact878 («conditional_rule.sum-completely-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(NormalSpace (sp43)) :=
  propLogic97 _ _ _ fact888 («conditional_rule.sum-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(CompletelyNormalSpace (sp43)) :=
  propLogic97 _ _ _ fact890 («conditional_rule.sum-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(PerfectlyNormalSpace (sp43)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(PreconnectedSpace (sp43)) :=
  have _h2309 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition264
  have _h2310 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(TopologyByExample.PathPreconnectedSpace (sp43)) :=
  have _h2313 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition264
  have _h2314 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic0 _ _ fact994 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : LocallyConnectedSpace (sp43) :=
  propLogic138 _ _ _ Shared03.fact417 fact951 («conditional_rule.sum-locally-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic0 _ _ fact993 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic12 _ _ _ fact984 fact1000 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  have _h2331 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition264
  have _h2332 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TotallyDisconnectedSpace (sp43)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(DiscreteTopology (sp43)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic138 _ _ _ Shared03.fact445 fact920 («conditional_rule.sum-countably-metacompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(CompactSpace (sp43)) :=
  propLogic97 _ _ _ fact978 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(ParacompactSpace (sp43)) :=
  propLogic97 _ _ _ fact923 («conditional_rule.sum-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : T0Space (sp37) :=
  propLogic178 _ _ fact189 fact189 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(T1Space (sp37)) :=
  propLogic179 _ _ fact195 («conditional_rule.sum-t1» (X := (TopologyByExample.OmegaOneTailKirch))
    (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(T2Space (sp37)) :=
  propLogic179 _ _ fact199 («conditional_rule.sum-t2» (X := (TopologyByExample.OmegaOneTailKirch))
    (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : ¬(T25Space (sp37)) :=
  propLogic179 _ _ fact201 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic179 _ _ fact206 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : ¬(RegularSpace (sp37)) :=
  propLogic179 _ _ fact210 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic179 _ _ fact212 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : NormalSpace (sp37) :=
  propLogic178 _ _ fact214 fact214 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic179 _ _ fact216 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic179 _ _ fact218 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : ¬(PreconnectedSpace (sp37)) :=
  have _h2375 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h2376 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOneTailKirch))
    (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  have _h2379 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h2380 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic0 _ _ fact1024 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : LocallyConnectedSpace (sp37) :=
  propLogic178 _ _ fact224 fact224 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic179 _ _ fact226 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic179 _ _ fact228 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic0 _ _ fact1023 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic8 _ _ _ fact1026 fact1024 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  have _h2395 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h2396 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic179 _ _ fact233 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic179 _ _ fact237 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic179 _ _ fact239 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic179 _ _ fact241 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic179 _ _ fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(DiscreteTopology (sp37)) :=
  propLogic179 _ _ fact236 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic179 _ _ fact245 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic179 _ _ fact247 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailKirch :=
  propLogic4 _ _ fact251 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailKirch :=
  propLogic3 _ _ fact1040 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : TopologyByExample.CountablyMetacompactSpace (sp37) :=
  propLogic178 _ _ fact1041 fact1041 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(CompactSpace (sp37)) :=
  propLogic179 _ _ fact192 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(ParacompactSpace (sp37)) :=
  propLogic179 _ _ fact252 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(T0Space TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
    TopologyByExample.OmegaOneTailBernsteinIndiscrete.not_t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(T0Space (sp11)) :=
  propLogic179 _ _ fact1045 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(T1Space TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic1 _ _ fact1045 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : ¬(T1Space (sp11)) :=
  propLogic179 _ _ fact1047 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(T2Space TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic1 _ _ fact1047 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(T2Space (sp11)) :=
  propLogic179 _ _ fact1049 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(T25Space TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic1 _ _ fact1049 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(T25Space (sp11)) :=
  propLogic179 _ _ fact1051 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete :=
    TopologyByExample.OmegaOneTailBernsteinIndiscrete.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete :=
  propLogic3 _ _ fact1053 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
    TopologyByExample.OmegaOneTailBernsteinIndiscrete.not_biconnectedSpace

private theorem fact1056 : ¬(Subsingleton TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic1 _ _ fact1055 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic12 _ _ _ fact1054 fact1056 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic179 _ _ fact1057 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(RegularSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
    TopologyByExample.OmegaOneTailBernsteinIndiscrete.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(RegularSpace (sp11)) :=
  propLogic179 _ _ fact1059 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic0 _ _ fact1059 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic179 _ _ fact1061 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : CompletelyNormalSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete
    := TopologyByExample.OmegaOneTailBernsteinIndiscrete.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : NormalSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete :=
  propLogic4 _ _ fact1063 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : NormalSpace (sp11) :=
  propLogic178 _ _ fact1064 fact1064 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : CompletelyNormalSpace (sp11) :=
  propLogic178 _ _ fact1063 fact1063 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : ¬(R0Space TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic27 _ _ _ fact1064 fact1061 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic0 _ _ fact1067 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic179 _ _ fact1068 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1070 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := by
  have h2465 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete :=
    TopologyByExample.OmegaOneTailBernsteinIndiscrete.nonempty
  exact h2465

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : ¬(PreconnectedSpace (sp11)) :=
  have _h2466 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  have _h2467 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : ¬(TopologyByExample.PathPreconnectedSpace (sp11)) :=
  have _h2470 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  have _h2471 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic0 _ _ fact1072 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : LocallyConnectedSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete
    := TopologyByExample.OmegaOneTailBernsteinIndiscrete.locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : LocallyConnectedSpace (sp11) :=
  propLogic178 _ _ fact1074 fact1074 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
    TopologyByExample.OmegaOneTailBernsteinIndiscrete.not_locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic179 _ _ fact1076 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic0 _ _ fact1076 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic179 _ _ fact1078 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  propLogic0 _ _ fact1071 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic8 _ _ _ fact1075 fact1072 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  have _h2488 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  have _h2489 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic1 _ _ fact1047 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic179 _ _ fact1083 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic1 _ _ fact1047 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic179 _ _ fact1085 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic1 _ _ fact1049 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic179 _ _ fact1087 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : ¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic9 _ _ _ fact1074 fact1076 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic179 _ _ fact1089 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic0 _ _ fact1045 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic179 _ _ fact1091 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic0 _ _ fact1059 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic0 _ _ fact1093 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(DiscreteTopology (sp11)) :=
  propLogic179 _ _ fact1094 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic179 _ _ fact1093 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic8 _ _ _ fact1074 fact1076 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic179 _ _ fact1097 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : CountablyCompactSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete
    := TopologyByExample.OmegaOneTailBernsteinIndiscrete.countablyCompactSpace

private theorem fact1100 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete :=
  propLogic4 _ _ fact1099 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete :=
  propLogic3 _ _ fact1100 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : TopologyByExample.CountablyMetacompactSpace (sp11) :=
  propLogic178 _ _ fact1101 fact1101 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(CompactSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
    TopologyByExample.OmegaOneTailBernsteinIndiscrete.not_compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(CompactSpace (sp11)) :=
  propLogic179 _ _ fact1103 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard10
