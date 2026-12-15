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
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.Pseudocircle
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RationalSequence
public import LeanPool.TopologyByExample.Spaces.RationalSequenceCompactification
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RayExtensionComb
public import LeanPool.TopologyByExample.Spaces.RayExtensionRudinArc
public import LeanPool.TopologyByExample.Spaces.RealExtensions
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
public import LeanPool.TopologyByExample.Spaces.SuslinCantorCone
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.UnitInterval
import LeanPool.TopologyByExample.Theorems.AlexandrovSpaces
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.ArcTransfers
import LeanPool.TopologyByExample.Theorems.BoundedClosedHausdorff
import LeanPool.TopologyByExample.Theorems.CWComplexProperties
import LeanPool.TopologyByExample.Theorems.CauchySequenceCompletion
import LeanPool.TopologyByExample.Theorems.ClosedDiscreteMetacompactExamples
import LeanPool.TopologyByExample.Theorems.ClosedSetMetricCollapse
import LeanPool.TopologyByExample.Theorems.CocountableTopology
import LeanPool.TopologyByExample.Theorems.CofiniteTopology
import LeanPool.TopologyByExample.Theorems.CoherentOpenUnion
import LeanPool.TopologyByExample.Theorems.CollectionwiseNormal
import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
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
import LeanPool.TopologyByExample.Theorems.SpecializationPairs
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

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard12

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := (TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := (TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := (TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := (TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.UniformCone ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.RadialPlane))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := (TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := (TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := (TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := (TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := (TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := (TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := (TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := (OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := (WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := (WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := (ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := (TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := (TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := (TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := ℕ → (OnePoint TopologyByExample.RationalSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := (ℚ) ⊕ (TopologyByExample.RationalExtensionPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (TopologyByExample.OverlappingInterval) ⊕ (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := OnePoint TopologyByExample.RationalSequence

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := TopologyByExample.IndiscreteLoopBlowUp (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := TopologyByExample.IndiscreteLoopBlowUp (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := TopologyByExample.IndiscreteTailBlowUp (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (TopologyByExample.ContinuumCube) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (TopologyByExample.KhalimskyLine) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (TopologyByExample.PosetTwoZeros) ⊕ (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (TopologyByExample.IntegerBroom) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := TopologyByExample.ClosedExtension (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := TopologyByExample.OpenExtension (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp76 := TopologyByExample.UniformCone (ℚ)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T0Space (sp54) :=
  propLogic138 _ _ _ Shared02.fact538 Shared01.fact931 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : ¬(T1Space (sp54)) :=
  propLogic100 _ _ _ Shared02.fact548 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : ¬(T2Space (sp54)) :=
  propLogic100 _ _ _ Shared02.fact550 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : ¬(T25Space (sp54)) :=
  propLogic100 _ _ _ Shared02.fact554 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact537 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(RegularSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact526 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(CompletelyRegularSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact527 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(NormalSpace (sp54)) :=
  propLogic97 _ _ _ Shared01.fact909 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(CompletelyNormalSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact524 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact546 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition10 : Nonempty TopologyByExample.IntegerBroom := by
  have h22 : Nonempty TopologyByExample.IntegerBroom := inferInstance
  exact h22

private theorem condition11 : Nonempty TopologyByExample.RadialPlane := by
  have h24 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h24

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(PreconnectedSpace (sp54)) :=
  have _h23 : Nonempty TopologyByExample.IntegerBroom := condition10
  have _h25 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(TopologyByExample.PathPreconnectedSpace (sp54)) :=
  have _h28 : Nonempty TopologyByExample.IntegerBroom := condition10
  have _h29 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.IntegerBroom))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact13 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(LocallyConnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact534 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(LocallyPathConnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact541 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact542 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic0 _ _ fact12 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic1 _ _ fact18 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  have _h44 : Nonempty TopologyByExample.IntegerBroom := condition10
  have _h45 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact552 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact551 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact553 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(ZeroDimensionalSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact555 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact547 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(DiscreteTopology (sp54)) :=
  propLogic100 _ _ _ Shared02.fact535 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact543 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic100 _ _ _ Shared02.fact523 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(TopologyByExample.CountablyMetacompactSpace (sp54)) :=
  propLogic97 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(CompactSpace (sp54)) :=
  propLogic97 _ _ _ Shared01.fact903 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(ParacompactSpace (sp54)) :=
  propLogic97 _ _ _ Shared01.fact927 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : T0Space (sp21) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact538 Shared01.fact931
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : ¬(T1Space (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact548
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : ¬(T2Space (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact550
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : ¬(T25Space (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(RegularSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(NormalSpace (sp21)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared01.fact909
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : PreconnectedSpace (sp21) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact530 Shared01.fact912
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : TopologyByExample.PathPreconnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact529 Shared01.fact897
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(LocallyConnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact542
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared01.fact899
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  propLogic8 _ _ _ fact43 fact48 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp21)))

private theorem fact50 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.RadialPlane) :=
  propLogic1 _ _ Shared01.fact909 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.RadialPlane)))

private theorem fact51 : ¬(TopologyByExample.UltraconnectedSpace (sp21)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact922 fact50
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic141 _ _ _ _ fact43 fact46 fact51 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp21)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact551
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact553
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact555
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact547
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(DiscreteTopology (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact535
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact543
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared02.fact523
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : ¬(TopologyByExample.CountablyMetacompactSpace (sp21)) :=
  propLogic71 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : ¬(CompactSpace (sp21)) :=
  propLogic71 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared01.fact903
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : ¬(ParacompactSpace (sp21)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact922 Shared01.fact927
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : T0Space (sp22) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact931 Shared01.fact727
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : T1Space (sp22) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact920 Shared03.fact371
    («conditional_rule.wedge-t1» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : T2Space (sp22) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact919 Shared03.fact370
    («conditional_rule.wedge-t2» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : T25Space (sp22) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact918 Shared00.fact1066
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : TopologyByExample.FunctionallyHausdorffSpace (sp22) :=
  propLogic70 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact917 Shared00.fact1052
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(RegularSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact905
    («conditional_rule.wedge-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact911
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : ¬(NormalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact909
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact910
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact928
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : PreconnectedSpace (sp22) :=
  propLogic70 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact912 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : TopologyByExample.PathPreconnectedSpace (sp22) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact897 Shared03.fact397
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : TopologyByExample.ArcConnectedSpace (sp22) :=
  propLogic70 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact896 Shared03.fact396
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : ¬(LocallyConnectedSpace (sp22)) :=
  propLogic74 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic74 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic74 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared00.fact1056
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact933
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RadialPlane)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  propLogic12 _ _ _ fact65 fact80 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic12 _ _ _ fact65 fact80 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact899
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact932
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact934
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact935
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact929
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(DiscreteTopology (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact915
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact907
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(TopologyByExample.CountablyMetacompactSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(CompactSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact903
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(ParacompactSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 Shared03.fact373 Shared01.fact927
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : T0Space (sp56) :=
  propLogic138 _ _ _ Shared02.fact839 Shared01.fact931 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : T1Space (sp56) :=
  propLogic138 _ _ _ Shared02.fact799 Shared01.fact920 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : T2Space (sp56) :=
  propLogic138 _ _ _ Shared02.fact798 Shared01.fact919 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(T25Space (sp56)) :=
  propLogic100 _ _ _ Shared01.fact483 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic100 _ _ _ Shared01.fact484 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(RegularSpace (sp56)) :=
  propLogic100 _ _ _ Shared02.fact807 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : ¬(CompletelyRegularSpace (sp56)) :=
  propLogic100 _ _ _ Shared02.fact808 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(NormalSpace (sp56)) :=
  propLogic100 _ _ _ Shared02.fact809 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(CompletelyNormalSpace (sp56)) :=
  propLogic100 _ _ _ Shared02.fact810 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic100 _ _ _ Shared01.fact492 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

private theorem condition104 : Nonempty TopologyByExample.KirchSpace := by
  have h214 : Nonempty TopologyByExample.KirchSpace := inferInstance
  exact h214

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(PreconnectedSpace (sp56)) :=
  have _h215 : Nonempty TopologyByExample.KirchSpace := condition104
  have _h216 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(TopologyByExample.PathPreconnectedSpace (sp56)) :=
  have _h219 : Nonempty TopologyByExample.KirchSpace := condition104
  have _h220 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KirchSpace)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact106 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : LocallyConnectedSpace (sp56) :=
  propLogic138 _ _ _ Shared02.fact826 Shared01.fact926 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(LocallyPathConnectedSpace (sp56)) :=
  propLogic100 _ _ _ Shared02.fact828 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic100 _ _ _ Shared02.fact824 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic0 _ _ fact105 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic97 _ _ _ Shared01.fact933 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic12 _ _ _ fact95 fact112 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  have _h237 : Nonempty TopologyByExample.KirchSpace := condition104
  have _h238 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic100 _ _ _ Shared01.fact496 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic100 _ _ _ Shared01.fact497 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(ZeroDimensionalSpace (sp56)) :=
  propLogic100 _ _ _ Shared01.fact498 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  propLogic100 _ _ _ Shared02.fact836 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(DiscreteTopology (sp56)) :=
  propLogic100 _ _ _ Shared02.fact823 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic100 _ _ _ Shared01.fact472 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic100 _ _ _ Shared01.fact473 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(TopologyByExample.CountablyMetacompactSpace (sp56)) :=
  propLogic97 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(CompactSpace (sp56)) :=
  propLogic100 _ _ _ Shared01.fact471 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(ParacompactSpace (sp56)) :=
  propLogic100 _ _ _ Shared01.fact490 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : T0Space (sp42) :=
  propLogic138 _ _ _ Shared03.fact941 Shared01.fact931 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : T1Space (sp42) :=
  propLogic138 _ _ _ Shared00.fact657 Shared01.fact920 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : T2Space (sp42) :=
  propLogic138 _ _ _ Shared01.fact890 Shared01.fact919 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : T25Space (sp42) :=
  propLogic138 _ _ _ Shared00.fact666 Shared01.fact918 («conditional_rule.sum-urysohn» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : TopologyByExample.FunctionallyHausdorffSpace (sp42) :=
  propLogic138 _ _ _ Shared00.fact636 Shared01.fact917
    («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(RegularSpace (sp42)) :=
  propLogic97 _ _ _ Shared01.fact905 («conditional_rule.sum-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic97 _ _ _ Shared01.fact911 («conditional_rule.sum-completely-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(NormalSpace (sp42)) :=
  propLogic97 _ _ _ Shared01.fact909 («conditional_rule.sum-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic97 _ _ _ Shared01.fact910 («conditional_rule.sum-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition135 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h281 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h281

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : ¬(PreconnectedSpace (sp42)) :=
  have _h282 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h283 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : ¬(TopologyByExample.PathPreconnectedSpace (sp42)) :=
  have _h286 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h287 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic0 _ _ fact137 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : LocallyConnectedSpace (sp42) :=
  propLogic138 _ _ _ Shared03.fact417 Shared01.fact926 («conditional_rule.sum-locally-connected» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic0 _ _ fact136 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic12 _ _ _ fact126 fact143 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  have _h304 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h305 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(DiscreteTopology (sp42)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(TopologyByExample.CountablyMetacompactSpace (sp42)) :=
  propLogic97 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(CompactSpace (sp42)) :=
  propLogic97 _ _ _ Shared01.fact903 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(ParacompactSpace (sp42)) :=
  propLogic97 _ _ _ Shared01.fact927 («conditional_rule.sum-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : T0Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact839 Shared01.fact931
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : T1Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact799 Shared01.fact920
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : T2Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact798 Shared01.fact919
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(T25Space (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact484
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(RegularSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(CompletelyRegularSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact808
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(NormalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact809
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact810
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact492
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : PreconnectedSpace (sp23) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact820 Shared01.fact912
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : ¬(TopologyByExample.PathPreconnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : LocallyConnectedSpace (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact826 Shared01.fact926
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact933
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  propLogic12 _ _ _ fact157 fact172 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic12 _ _ _ fact157 fact172 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact899
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact496
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact497
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact498
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact836
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(DiscreteTopology (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared02.fact823
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact472
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact473
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(TopologyByExample.CountablyMetacompactSpace (sp23)) :=
  propLogic71 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(CompactSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact471
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(ParacompactSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared01.fact922 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(T0Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact508
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(T1Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact511
    («conditional_rule.wedge-t1» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(T2Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact495
    («conditional_rule.wedge-t2» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(T25Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact496
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact497
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(RegularSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared01.fact905
    («conditional_rule.wedge-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared01.fact911
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(NormalSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared01.fact909
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : ¬(CompletelyNormalSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared01.fact910
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact501
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : PreconnectedSpace (sp2) :=
  propLogic109 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared01.fact912 Shared02.fact490
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared01.fact897 Shared02.fact494
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : ¬(TopologyByExample.ArcConnectedSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact482
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : LocallyConnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared01.fact926 Shared02.fact484
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact485
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact500
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  propLogic196 _ _ _ fact186 fact194 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp2)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic8 _ _ _ fact199 fact200 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact510
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact512
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RadialPlane)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact513
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact514
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact492
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact509
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(DiscreteTopology (sp2)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact493
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact502
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared02.fact486
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(TopologyByExample.CountablyMetacompactSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : ¬(CompactSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared01.fact903
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(ParacompactSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared02.fact498 Shared01.fact927
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : T0Space (sp26) :=
  propLogic105 _ _ fact94 («conditional_rule.uniform-cone-t0» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : T1Space (sp26) :=
  propLogic105 _ _ fact95 («conditional_rule.uniform-cone-t1» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : T2Space (sp26) :=
  propLogic4 _ _ fact96 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : ¬(T25Space (sp26)) :=
  propLogic107 _ _ fact97 («conditional_rule.uniform-cone-urysohn» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic107 _ _ fact98 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(RegularSpace (sp26)) :=
  propLogic32 _ _ fact99 («conditional_rule.uniform-cone-regular-reflection» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic107 _ _ fact100 («conditional_rule.uniform-cone-completely-regular» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : ¬(NormalSpace (sp26)) :=
  propLogic32 _ _ fact101 («conditional_rule.uniform-cone-normal-reflection» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic32 _ _ fact102 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic13 _ _ fact103 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : TopologyByExample.PathPreconnectedSpace (sp26) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : PreconnectedSpace (sp26) :=
  propLogic3 _ _ fact226 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : TopologyByExample.ArcConnectedSpace (sp26) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : LocallyConnectedSpace (sp26) :=
  propLogic4 _ _ fact108 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : ¬(LocallyPathConnectedSpace (sp26)) :=
  propLogic32 _ _ fact109 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic0 _ _ fact230 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp26)))

private theorem condition232 : Nonempty (sp56) := by
  have h481 : Nonempty TopologyByExample.KirchSpace := condition104
  let : Nonempty TopologyByExample.KirchSpace := h481
  have h480 : Nonempty (sp56) := inferInstance
  exact h480

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  have _h482 : Nonempty (sp56) := condition232
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact233 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  have _h487 : Nonempty (sp56) := condition232
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (sp56)))

private theorem fact236 : ¬(Subsingleton (sp26)) :=
  propLogic1 _ _ fact233 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic48 _ _ _ fact226 fact236 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic32 _ _ fact120 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : ¬(DiscreteTopology (sp26)) :=
  propLogic0 _ _ fact238 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic9 _ _ _ fact227 fact239 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic0 _ _ fact219 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(ZeroDimensionalSpace (sp26)) :=
  have _h502 : Nonempty (sp56) := condition232
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  have _h505 : Nonempty (sp56) := condition232
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact244 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic32 _ _ fact121 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(TopologyByExample.CountablyMetacompactSpace (sp26)) :=
  propLogic107 _ _ fact122 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(CompactSpace (sp26)) :=
  propLogic32 _ _ fact123 («conditional_rule.uniform-cone-compact-reflection» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(ParacompactSpace (sp26)) :=
  propLogic13 _ _ fact124 («conditional_rule.uniform-cone-paracompact» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : T0Space (sp16) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared03.fact941 Shared01.fact931
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : T1Space (sp16) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact657 Shared01.fact920
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : T2Space (sp16) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared01.fact890 Shared01.fact919
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : T25Space (sp16) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact666 Shared01.fact918
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : TopologyByExample.FunctionallyHausdorffSpace (sp16) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact636 Shared01.fact917
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : ¬(RegularSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared01.fact905
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared01.fact911
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(NormalSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared01.fact909
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared01.fact910
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared03.fact464
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : PreconnectedSpace (sp16) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared03.fact437 Shared01.fact912
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : TopologyByExample.PathPreconnectedSpace (sp16) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared03.fact455 Shared01.fact897
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : TopologyByExample.ArcConnectedSpace (sp16) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared03.fact454 Shared01.fact896
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : LocallyConnectedSpace (sp16) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared03.fact417 Shared01.fact926
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition264 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := by
  have h548 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h548

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  have _h549 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition264
  propLogic69 _ _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared03.fact437 Shared01.fact912
    Shared01.fact923 («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic1 _ _ fact265 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact660
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact665
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact669
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(DiscreteTopology (sp16)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact632
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared00.fact617
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(TopologyByExample.CountablyMetacompactSpace (sp16)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(CompactSpace (sp16)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared01.fact903
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(ParacompactSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact922 Shared01.fact927
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(T0Space (sp47)) :=
  propLogic47 _ _ Shared01.fact922 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(T0Space (sp17)) :=
  propLogic93 _ _ _ fact279 («conditional_rule.sum-t0» (X := (TopologyByExample.RadialPlane)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(T1Space (sp47)) :=
  propLogic1 _ _ fact279 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : ¬(T1Space (sp17)) :=
  propLogic93 _ _ _ fact281 («conditional_rule.sum-t1» (X := (TopologyByExample.RadialPlane)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : LocallyPathConnectedSpace (sp47) :=
  propLogic45 _ _ _ Shared01.fact922 Shared01.fact925
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic47 _ _ Shared01.fact922
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : ¬(T2Space (sp47)) :=
  propLogic10 _ _ _ fact283 fact284 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(T2Space (sp17)) :=
  propLogic93 _ _ _ fact285 («conditional_rule.sum-t2» (X := (TopologyByExample.RadialPlane)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : ¬(T25Space (sp47)) :=
  propLogic1 _ _ fact285 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(T25Space (sp17)) :=
  propLogic93 _ _ _ fact287 («conditional_rule.sum-urysohn» (X := (TopologyByExample.RadialPlane))
    (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic0 _ _ fact287 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic93 _ _ _ fact289 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(RegularSpace (sp47)) :=
  propLogic46 _ _ _ Shared01.fact922 Shared01.fact905
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(RegularSpace (sp17)) :=
  propLogic93 _ _ _ fact291 («conditional_rule.sum-regular» (X := (TopologyByExample.RadialPlane))
    (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : ¬(CompletelyRegularSpace (sp47)) :=
  propLogic44 _ _ _ Shared01.fact922 Shared01.fact911
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic93 _ _ _ fact293 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(NormalSpace (sp47)) :=
  propLogic46 _ _ _ Shared01.fact922 Shared01.fact909
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : ¬(NormalSpace (sp17)) :=
  propLogic93 _ _ _ fact295 («conditional_rule.sum-normal» (X := (TopologyByExample.RadialPlane))
    (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic44 _ _ _ Shared01.fact922 Shared01.fact910
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic93 _ _ _ fact297 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic46 _ _ _ Shared01.fact922 Shared01.fact928
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic93 _ _ _ fact299 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

private theorem condition301 : Nonempty (sp47) := by
  have h623 : Nonempty (sp47) := inferInstance
  exact h623

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact302 : ¬(PreconnectedSpace (sp17)) :=
  have _h622 : Nonempty TopologyByExample.RadialPlane := condition11
  have _h624 : Nonempty (sp47) := condition301
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(TopologyByExample.PathPreconnectedSpace (sp17)) :=
  have _h627 : Nonempty TopologyByExample.RadialPlane := condition11
  have _h628 : Nonempty (sp47) := condition301
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.RadialPlane))
    (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic0 _ _ fact303 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : LocallyConnectedSpace (sp47) :=
  propLogic45 _ _ _ Shared01.fact922 Shared01.fact926
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : LocallyConnectedSpace (sp17) :=
  propLogic137 _ _ _ Shared01.fact926 fact305 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : LocallyPathConnectedSpace (sp17) :=
  propLogic137 _ _ _ Shared01.fact925 fact283 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic93 _ _ _ fact284 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  propLogic0 _ _ fact302 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic8 _ _ _ fact306 fact303 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  have _h645 : Nonempty TopologyByExample.RadialPlane := condition11
  have _h646 : Nonempty (sp47) := condition301
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic47 _ _ Shared01.fact922
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic93 _ _ _ fact312 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic0 _ _ fact312 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic93 _ _ _ fact314 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact285 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic93 _ _ _ fact316 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic47 _ _ Shared01.fact922 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic93 _ _ _ fact318 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  propLogic0 _ _ fact279 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic93 _ _ _ fact320 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

private theorem fact322 : ¬(WeaklyLocallyCompactSpace TopologyByExample.RadialPlane) :=
  propLogic27 _ _ _ Shared01.fact919 Shared01.fact905 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.RadialPlane)))

private theorem fact323 : ¬(WeaklyLocallyCompactSpace (sp47)) :=
  propLogic46 _ _ _ Shared01.fact922 fact322
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact323 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(DiscreteTopology (sp17)) :=
  propLogic93 _ _ _ fact324 («conditional_rule.sum-discrete» (X := (TopologyByExample.RadialPlane))
    (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic0 _ _ fact291 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic93 _ _ _ fact326 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic0 _ _ fact326 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic93 _ _ _ fact328 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact330 : ¬(TopologyByExample.CountablyMetacompactSpace (sp47)) :=
  propLogic44 _ _ _ Shared01.fact922 Shared01.fact913
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : ¬(TopologyByExample.CountablyMetacompactSpace (sp17)) :=
  propLogic93 _ _ _ fact330 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(CompactSpace (sp47)) :=
  propLogic44 _ _ _ Shared01.fact922 Shared01.fact903
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(CompactSpace (sp17)) :=
  propLogic93 _ _ _ fact332 («conditional_rule.sum-compact» (X := (TopologyByExample.RadialPlane))
    (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(ParacompactSpace (sp47)) :=
  propLogic46 _ _ _ Shared01.fact922 Shared01.fact927
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(ParacompactSpace (sp17)) :=
  propLogic93 _ _ _ fact334 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : T0Space (sp53) :=
  propLogic138 _ _ _ Shared03.fact533 Shared01.fact931 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(T1Space (sp53)) :=
  propLogic100 _ _ _ Shared03.fact550 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(T2Space (sp53)) :=
  propLogic100 _ _ _ Shared03.fact529 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(T25Space (sp53)) :=
  propLogic100 _ _ _ Shared03.fact553 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact534 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(RegularSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact548 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(CompletelyRegularSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact535 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : ¬(NormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact528 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact532 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact547 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition346 : Nonempty TopologyByExample.KhalimskyLine := by
  have h717 : Nonempty TopologyByExample.KhalimskyLine := inferInstance
  exact h717

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(PreconnectedSpace (sp53)) :=
  have _h718 : Nonempty TopologyByExample.KhalimskyLine := condition346
  have _h719 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  have _h722 : Nonempty TopologyByExample.KhalimskyLine := condition346
  have _h723 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KhalimskyLine))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact348 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : LocallyConnectedSpace (sp53) :=
  propLogic138 _ _ _ Shared03.fact545 Shared01.fact926 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : LocallyPathConnectedSpace (sp53) :=
  propLogic138 _ _ _ Shared03.fact544 Shared01.fact925
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic0 _ _ fact347 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic8 _ _ _ fact350 fact348 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h738 : Nonempty TopologyByExample.KhalimskyLine := condition346
  have _h739 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact551 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact549 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact552 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact554 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  propLogic97 _ _ _ Shared01.fact929 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(DiscreteTopology (sp53)) :=
  propLogic100 _ _ _ Shared03.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact530 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact531 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(TopologyByExample.CountablyMetacompactSpace (sp53)) :=
  propLogic97 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(CompactSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact522 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(ParacompactSpace (sp53)) :=
  propLogic97 _ _ _ Shared01.fact927 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(T0Space (sp48)) :=
  propLogic47 _ _ Shared01.fact922 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(T1Space (sp48)) :=
  propLogic1 _ _ fact367 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic45 _ _ _ Shared01.fact922 Shared01.fact897
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(TopologyByExample.ArcConnectedSpace (sp48)) :=
  propLogic24 _ _ Shared01.fact922 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(T2Space (sp48)) :=
  propLogic10 _ _ _ fact369 fact370 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(T25Space (sp48)) :=
  propLogic1 _ _ fact371 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic0 _ _ fact372 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : ¬(RegularSpace (sp48)) :=
  propLogic46 _ _ _ Shared01.fact922 Shared01.fact905
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(CompletelyRegularSpace (sp48)) :=
  propLogic44 _ _ _ Shared01.fact922 Shared01.fact911
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : ¬(NormalSpace (sp48)) :=
  propLogic46 _ _ _ Shared01.fact922 Shared01.fact909
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic44 _ _ _ Shared01.fact922 Shared01.fact910
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic46 _ _ _ Shared01.fact922 Shared01.fact928
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : PreconnectedSpace (sp48) :=
  propLogic43 _ _ _ Shared01.fact922 Shared01.fact912
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : LocallyConnectedSpace (sp48) :=
  propLogic45 _ _ _ Shared01.fact922 Shared01.fact926
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : LocallyPathConnectedSpace (sp48) :=
  propLogic45 _ _ _ Shared01.fact922 Shared01.fact925
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic47 _ _ Shared01.fact922
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic24 _ _ Shared01.fact922 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact383 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  propLogic47 _ _ Shared01.fact922
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic47 _ _ Shared01.fact922
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic0 _ _ fact386 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic1 _ _ fact371 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(ZeroDimensionalSpace (sp48)) :=
  propLogic47 _ _ Shared01.fact922 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  propLogic0 _ _ fact367 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp48)))

private theorem fact391 : ¬(WeaklyLocallyCompactSpace (sp48)) :=
  propLogic46 _ _ _ Shared01.fact922 fact322
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact391 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic0 _ _ fact374 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic0 _ _ fact393 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : ¬(TopologyByExample.CountablyMetacompactSpace (sp48)) :=
  propLogic44 _ _ _ Shared01.fact922 Shared01.fact913
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(CompactSpace (sp48)) :=
  propLogic44 _ _ _ Shared01.fact922 Shared01.fact903
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : ¬(ParacompactSpace (sp48)) :=
  propLogic46 _ _ _ Shared01.fact922 Shared01.fact927
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : PreconnectedSpace (sp47) :=
  propLogic43 _ _ _ Shared01.fact922 Shared01.fact912
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : TopologyByExample.PathPreconnectedSpace (sp47) :=
  propLogic45 _ _ _ Shared01.fact922 Shared01.fact897
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : TopologyByExample.ArcConnectedSpace (sp47) :=
  propLogic43 _ _ _ Shared01.fact922 Shared01.fact896
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  propLogic24 _ _ Shared01.fact922 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact401 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  propLogic47 _ _ Shared01.fact922
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : ¬(T0Space (sp61)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(T1Space (sp61)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(T2Space (sp61)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : ¬(T25Space (sp61)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(RegularSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact905 («conditional_rule.sum-regular» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(CompletelyRegularSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact911 («conditional_rule.sum-completely-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(NormalSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact909 («conditional_rule.sum-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(CompletelyNormalSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact910 («conditional_rule.sum-completely-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(PerfectlyNormalSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact928 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition414 : Nonempty ℝ := by
  have h859 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h859

private theorem condition415 : Nonempty (WithTopology Bool ⊤) := by
  have h862 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h862
  have h861 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h862
    exact (inferInstance))
  exact h861

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition416 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h860 : Nonempty ℝ := condition414
  let : Nonempty ℝ := h860
  have h863 : Nonempty (WithTopology Bool ⊤) := condition415
  let : Nonempty (WithTopology Bool ⊤) := h863
  have h858 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h858

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(PreconnectedSpace (sp61)) :=
  have _h864 : Nonempty (ℝ × WithTopology Bool ⊤) := condition416
  have _h865 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  have _h868 : Nonempty (ℝ × WithTopology Bool ⊤) := condition416
  have _h869 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact418 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : LocallyConnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact209 Shared01.fact926 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : LocallyPathConnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact210 Shared01.fact925
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : TopologyByExample.LocallyArcConnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact205 Shared01.fact924
    («conditional_rule.sum-locally-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic0 _ _ fact417 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp61)))

private theorem fact424 : ¬(TopologyByExample.HasCountableDispersionSet (sp61)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic1 _ _ fact424 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  have _h886 : Nonempty (ℝ × WithTopology Bool ⊤) := condition416
  have _h887 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(TotallyDisconnectedSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(TotallySeparatedSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(ZeroDimensionalSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(DiscreteTopology (sp61)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(TopologyByExample.CountablyMetacompactSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : ¬(CompactSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(ParacompactSpace (sp61)) :=
  propLogic93 _ _ _ Shared01.fact927 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : T0Space (sp55) :=
  propLogic178 _ _ Shared01.fact931 Shared01.fact931 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : T1Space (sp55) :=
  propLogic178 _ _ Shared01.fact920 Shared01.fact920 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : T2Space (sp55) :=
  propLogic178 _ _ Shared01.fact919 Shared01.fact919 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : T25Space (sp55) :=
  propLogic178 _ _ Shared01.fact918 Shared01.fact918 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : TopologyByExample.FunctionallyHausdorffSpace (sp55) :=
  propLogic178 _ _ Shared01.fact917 Shared01.fact917 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(RegularSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact905 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(CompletelyRegularSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact911 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(NormalSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact909 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(CompletelyNormalSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact910 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact928 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(PreconnectedSpace (sp55)) :=
  have _h932 : Nonempty TopologyByExample.RadialPlane := condition11
  have _h933 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  have _h936 : Nonempty TopologyByExample.RadialPlane := condition11
  have _h937 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.RadialPlane))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact449 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : LocallyConnectedSpace (sp55) :=
  propLogic178 _ _ Shared01.fact926 Shared01.fact926 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : LocallyPathConnectedSpace (sp55) :=
  propLogic178 _ _ Shared01.fact925 Shared01.fact925 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : TopologyByExample.LocallyArcConnectedSpace (sp55) :=
  propLogic178 _ _ Shared01.fact924 Shared01.fact924 («conditional_rule.sum-locally-arc-connected»
    (X := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic0 _ _ fact448 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact933 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic12 _ _ _ fact439 fact455 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h954 : Nonempty TopologyByExample.RadialPlane := condition11
  have _h955 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact932 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact934 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact935 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact929 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : ¬(DiscreteTopology (sp55)) :=
  propLogic179 _ _ Shared01.fact915 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact906 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact907 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : ¬(TopologyByExample.CountablyMetacompactSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(CompactSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact903 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : ¬(ParacompactSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact927 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : ¬(T0Space (sp52)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : ¬(T1Space (sp52)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : ¬(T2Space (sp52)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : ¬(T25Space (sp52)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp52)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

private theorem fact473 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.RayExtensionRudinArc :=
    TopologyByExample.RayExtensionRudinArc.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : ¬(CompletelyNormalSpace TopologyByExample.RayExtensionRudinArc) :=
    TopologyByExample.RayExtensionRudinArc.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(PerfectlyNormalSpace TopologyByExample.RayExtensionRudinArc) :=
  propLogic1 _ _ fact474 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.RayExtensionRudinArc)))

private theorem fact476 : ¬(IndiscreteTopology TopologyByExample.RayExtensionRudinArc) :=
  propLogic0 _ _ fact475 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

private theorem fact477 : ¬(R0Space TopologyByExample.RayExtensionRudinArc) :=
  propLogic7 _ _ _ fact473 fact476 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : ¬(RegularSpace TopologyByExample.RayExtensionRudinArc) :=
  propLogic1 _ _ fact477 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(RegularSpace (sp52)) :=
  propLogic93 _ _ _ fact478 («conditional_rule.sum-regular» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RayExtensionRudinArc :=
  propLogic3 _ _ fact473 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(CompletelyRegularSpace TopologyByExample.RayExtensionRudinArc) :=
  propLogic2 _ _ _ fact480 fact476 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : ¬(CompletelyRegularSpace (sp52)) :=
  propLogic93 _ _ _ fact481 («conditional_rule.sum-completely-regular» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : NormalSpace TopologyByExample.RayExtensionRudinArc :=
  propLogic3 _ _ fact473 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : NormalSpace (sp52) :=
  propLogic137 _ _ _ Shared01.fact220 fact483 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : ¬(CompletelyNormalSpace (sp52)) :=
  propLogic93 _ _ _ fact474 («conditional_rule.sum-completely-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic93 _ _ _ fact475 («conditional_rule.sum-perfectly-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

private theorem condition487 : Nonempty TopologyByExample.RayExtensionRudinArc := by
  have h1013 : Nonempty TopologyByExample.RayExtensionRudinArc :=
    TopologyByExample.RayExtensionRudinArc.nonempty
  exact h1013

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : ¬(PreconnectedSpace (sp52)) :=
  have _h1012 : Nonempty (ℝ × WithTopology Bool ⊤) := condition416
  have _h1014 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(TopologyByExample.PathPreconnectedSpace (sp52)) :=
  have _h1017 : Nonempty (ℝ × WithTopology Bool ⊤) := condition416
  have _h1018 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(TopologyByExample.ArcConnectedSpace (sp52)) :=
  propLogic0 _ _ fact489 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RayExtensionRudinArc :=
    TopologyByExample.RayExtensionRudinArc.locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : LocallyPathConnectedSpace TopologyByExample.RayExtensionRudinArc :=
  propLogic4 _ _ fact491 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : LocallyConnectedSpace TopologyByExample.RayExtensionRudinArc :=
  propLogic3 _ _ fact492 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : LocallyConnectedSpace (sp52) :=
  propLogic137 _ _ _ Shared01.fact209 fact493 («conditional_rule.sum-locally-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : LocallyPathConnectedSpace (sp52) :=
  propLogic137 _ _ _ Shared01.fact210 fact492 («conditional_rule.sum-locally-path-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : TopologyByExample.LocallyArcConnectedSpace (sp52) :=
  propLogic137 _ _ _ Shared01.fact205 fact491 («conditional_rule.sum-locally-arc-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic0 _ _ fact488 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(TopologyByExample.HasCountableDispersionSet (sp52)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic1 _ _ fact498 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  have _h1039 : Nonempty (ℝ × WithTopology Bool ⊤) := condition416
  have _h1040 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(ZeroDimensionalSpace (sp52)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(DiscreteTopology (sp52)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RayExtensionRudinArc) :=
    TopologyByExample.RayExtensionRudinArc.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(TopologyByExample.CountablyMetacompactSpace (sp52)) :=
  propLogic93 _ _ _ fact509 («conditional_rule.sum-countably-metacompact» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(CompactSpace (sp52)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

private theorem fact512 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.RayExtensionRudinArc) :=
  propLogic1 _ _ fact509 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(ParacompactSpace TopologyByExample.RayExtensionRudinArc) :=
  propLogic1 _ _ fact512 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : ¬(ParacompactSpace (sp52)) :=
  propLogic93 _ _ _ fact513 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionRudinArc)))

private theorem condition515 : Nonempty TopologyByExample.RayExtensionComb := by
  have h1070 : Nonempty TopologyByExample.RayExtensionComb :=
    TopologyByExample.RayExtensionComb.nonempty
  exact h1070

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : ¬(T0Space (sp60)) :=
  have _h1069 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1071 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(T1Space (sp60)) :=
  have _h1074 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1075 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : ¬(T2Space (sp60)) :=
  have _h1078 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1079 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : ¬(T25Space (sp60)) :=
  have _h1082 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1083 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  have _h1086 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1087 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

private theorem fact521 : TopologyByExample.UltraconnectedSpace TopologyByExample.RayExtensionComb
    := TopologyByExample.RayExtensionComb.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(LocallyConnectedSpace TopologyByExample.RayExtensionComb) :=
    TopologyByExample.RayExtensionComb.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(LocallyPathConnectedSpace TopologyByExample.RayExtensionComb) :=
  propLogic1 _ _ fact522 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : ¬(IndiscreteTopology TopologyByExample.RayExtensionComb) :=
  propLogic0 _ _ fact523 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.RayExtensionComb)))

private theorem fact525 : ¬(R0Space TopologyByExample.RayExtensionComb) :=
  propLogic7 _ _ _ fact521 fact524 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(RegularSpace TopologyByExample.RayExtensionComb) :=
  propLogic1 _ _ fact525 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(RegularSpace (sp60)) :=
  have _h1098 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1099 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic93 _ _ _ fact526 («conditional_rule.product-regular» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : T0Space TopologyByExample.RayExtensionComb :=
    TopologyByExample.RayExtensionComb.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RayExtensionComb :=
  propLogic3 _ _ fact521 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.RayExtensionComb)
    := TopologyByExample.RayExtensionComb.not_biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : ¬(Subsingleton TopologyByExample.RayExtensionComb) :=
  propLogic1 _ _ fact530 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RayExtensionComb) :=
  propLogic12 _ _ _ fact529 fact531 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(CompletelyRegularSpace TopologyByExample.RayExtensionComb) :=
  propLogic38 _ _ _ fact528 fact532 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : ¬(CompletelyRegularSpace (sp60)) :=
  have _h1110 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1111 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic93 _ _ _ fact533 («conditional_rule.product-completely-regular» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : CompletelyNormalSpace TopologyByExample.RayExtensionComb :=
    TopologyByExample.RayExtensionComb.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : NormalSpace TopologyByExample.RayExtensionComb :=
  propLogic4 _ _ fact535 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : NormalSpace (sp60) :=
  have _h1116 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic45 _ _ _ Shared03.fact596 fact536 («conditional_rule.product-indiscrete-left-normal» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : CompletelyNormalSpace (sp60) :=
  have _h1119 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic43 _ _ _ Shared03.fact596 fact535
    («conditional_rule.product-indiscrete-left-completely-normal» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RayExtensionComb) :=
    TopologyByExample.RayExtensionComb.not_countablyMetacompactSpace

private theorem fact540 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.RayExtensionComb) :=
  propLogic1 _ _ fact539 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(PerfectlyNormalSpace TopologyByExample.RayExtensionComb) :=
  propLogic1 _ _ fact540 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(PerfectlyNormalSpace (sp60)) :=
  have _h1126 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic28 _ _ fact541 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RayExtensionComb :=
  propLogic3 _ _ fact521 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : PreconnectedSpace TopologyByExample.RayExtensionComb :=
  propLogic3 _ _ fact543 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : PreconnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact615 fact544 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : TopologyByExample.PathPreconnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact634 fact543 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : TopologyByExample.ArcConnectedSpace TopologyByExample.RayExtensionComb
    := TopologyByExample.RayExtensionComb.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RayExtensionComb) :=
  propLogic48 _ _ _ fact543 fact531 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : TopologyByExample.ArcConnectedSpace (sp60) :=
  propLogic130 _ _ _ _ Shared03.fact695 fact547 fact548
    («conditional_rule.product-ultraconnected-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(LocallyConnectedSpace (sp60)) :=
  have _h1141 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1142 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic93 _ _ _ fact522 («conditional_rule.product-locally-connected» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(LocallyPathConnectedSpace (sp60)) :=
  have _h1145 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1146 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic93 _ _ _ fact523 («conditional_rule.product-locally-path-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact551 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic194 _ _ _ Shared03.fact597 fact531
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic1 _ _ fact553 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : TopologyByExample.StronglyConnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact624 fact529 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  have _h1157 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1158 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(TotallyDisconnectedSpace (sp60)) :=
  have _h1161 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1162 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : ¬(TotallySeparatedSpace (sp60)) :=
  have _h1165 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1166 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : ¬(ZeroDimensionalSpace TopologyByExample.RayExtensionComb) :=
  propLogic9 _ _ _ fact544 fact524 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(ZeroDimensionalSpace (sp60)) :=
  have _h1171 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1172 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic93 _ _ _ fact559 («conditional_rule.product-zero-dimensional» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  have _h1175 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1176 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(DiscreteTopology (sp60)) :=
  have _h1179 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  have _h1182 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1183 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  have _h1186 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1187 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(TopologyByExample.CountablyMetacompactSpace (sp60)) :=
  have _h1190 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic28 _ _ fact539 («conditional_rule.product-countably-metacompact-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

private theorem fact566 : ¬(CountablyCompactSpace TopologyByExample.RayExtensionComb) :=
  propLogic0 _ _ fact540 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : ¬(CompactSpace TopologyByExample.RayExtensionComb) :=
  propLogic0 _ _ fact566 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(CompactSpace (sp60)) :=
  have _h1197 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1198 : Nonempty TopologyByExample.RayExtensionComb := condition515
  propLogic93 _ _ _ fact567 («conditional_rule.product-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(ParacompactSpace TopologyByExample.RayExtensionComb) :=
  propLogic1 _ _ fact540 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(ParacompactSpace (sp60)) :=
  have _h1203 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic28 _ _ fact569 («conditional_rule.product-paracompact-second-factor» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RayExtensionComb)))

private theorem fact571 : ∀ s : Set TopologyByExample.RayExtensionComb, s.Infinite → ∃ x, AccPt x
    (𝓟 s) :=
  propLogic3 _ _ fact521 (fun _ ↦ «conditional_rule.ultraconnected-implies-limit-point-compact» (X
    := (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(T1Space TopologyByExample.RayExtensionComb) :=
  propLogic10 _ _ _ fact571 fact566 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.RayExtensionComb)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(T2Space TopologyByExample.RayExtensionComb) :=
  propLogic1 _ _ fact572 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(T25Space TopologyByExample.RayExtensionComb) :=
  propLogic1 _ _ fact573 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RayExtensionComb) :=
  propLogic0 _ _ fact523 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RayExtensionComb) :=
  propLogic1 _ _ fact530 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(TotallyDisconnectedSpace TopologyByExample.RayExtensionComb) :=
  propLogic0 _ _ fact548 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(TotallySeparatedSpace TopologyByExample.RayExtensionComb) :=
  propLogic1 _ _ fact532 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.RayExtensionComb)
    := TopologyByExample.RayExtensionComb.not_scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(DiscreteTopology TopologyByExample.RayExtensionComb) :=
  propLogic0 _ _ fact522 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.RayExtensionComb) :=
  propLogic0 _ _ fact541 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.RayExtensionComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RayExtensionComb) :=
  propLogic0 _ _ fact581 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.RayExtensionComb)))

private theorem condition583 : Nonempty TopologyByExample.RayExtensionBernsteinCone := by
  have h1229 : Nonempty TopologyByExample.RayExtensionBernsteinCone :=
    TopologyByExample.RayExtensionBernsteinCone.nonempty
  exact h1229

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : ¬(T0Space (sp50)) :=
  have _h1228 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1230 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(T1Space (sp50)) :=
  have _h1233 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1234 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(T2Space (sp50)) :=
  have _h1237 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1238 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(T25Space (sp50)) :=
  have _h1241 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1242 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  have _h1245 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1246 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

private theorem fact589 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.RayExtensionBernsteinCone :=
    TopologyByExample.RayExtensionBernsteinCone.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(LocallyPathConnectedSpace TopologyByExample.RayExtensionBernsteinCone)
    := TopologyByExample.RayExtensionBernsteinCone.not_locallyPathConnectedSpace

private theorem fact591 : ¬(IndiscreteTopology TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic0 _ _ fact590 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.RayExtensionBernsteinCone)))

private theorem fact592 : ¬(R0Space TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic7 _ _ _ fact589 fact591 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : ¬(RegularSpace TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic1 _ _ fact592 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(RegularSpace (sp50)) :=
  have _h1255 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1256 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic93 _ _ _ fact593 («conditional_rule.product-regular» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RayExtensionBernsteinCone :=
  propLogic3 _ _ fact589 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(CompletelyRegularSpace TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic2 _ _ _ fact595 fact591 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(CompletelyRegularSpace (sp50)) :=
  have _h1263 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1264 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic93 _ _ _ fact596 («conditional_rule.product-completely-regular» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : CompletelyNormalSpace TopologyByExample.RayExtensionBernsteinCone :=
    TopologyByExample.RayExtensionBernsteinCone.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : NormalSpace TopologyByExample.RayExtensionBernsteinCone :=
  propLogic4 _ _ fact598 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : NormalSpace (sp50) :=
  have _h1269 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic45 _ _ _ Shared03.fact596 fact599 («conditional_rule.product-indiscrete-left-normal» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : CompletelyNormalSpace (sp50) :=
  have _h1272 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic43 _ _ _ Shared03.fact596 fact598
    («conditional_rule.product-indiscrete-left-completely-normal» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RayExtensionBernsteinCone) :=
    TopologyByExample.RayExtensionBernsteinCone.not_countablyMetacompactSpace

private theorem fact603 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic1 _ _ fact602 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(PerfectlyNormalSpace TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic1 _ _ fact603 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : ¬(PerfectlyNormalSpace (sp50)) :=
  have _h1279 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic28 _ _ fact604 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RayExtensionBernsteinCone :=
  propLogic3 _ _ fact589 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : PreconnectedSpace TopologyByExample.RayExtensionBernsteinCone :=
  propLogic3 _ _ fact606 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : PreconnectedSpace (sp50) :=
  propLogic49 _ _ _ Shared03.fact615 fact607 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : TopologyByExample.PathPreconnectedSpace (sp50) :=
  propLogic49 _ _ _ Shared03.fact634 fact606 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.RayExtensionBernsteinCone :=
    TopologyByExample.RayExtensionBernsteinCone.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RayExtensionBernsteinCone) :=
    TopologyByExample.RayExtensionBernsteinCone.not_biconnectedSpace

private theorem fact612 : ¬(Subsingleton TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic1 _ _ fact611 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic48 _ _ _ fact606 fact612 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : TopologyByExample.ArcConnectedSpace (sp50) :=
  propLogic130 _ _ _ _ Shared03.fact695 fact610 fact613
    («conditional_rule.product-ultraconnected-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : LocallyConnectedSpace TopologyByExample.RayExtensionBernsteinCone :=
    TopologyByExample.RayExtensionBernsteinCone.locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : LocallyConnectedSpace (sp50) :=
  propLogic49 _ _ _ Shared03.fact631 fact615 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(LocallyPathConnectedSpace (sp50)) :=
  have _h1298 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1299 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic93 _ _ _ fact590 («conditional_rule.product-locally-path-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic0 _ _ fact617 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic194 _ _ _ Shared03.fact597 fact612
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic1 _ _ fact619 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : TopologyByExample.StronglyConnectedSpace (sp50) :=
  propLogic49 _ _ _ Shared03.fact624 fact595 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  have _h1310 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1311 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : ¬(TotallyDisconnectedSpace (sp50)) :=
  have _h1314 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1315 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : ¬(TotallySeparatedSpace (sp50)) :=
  have _h1318 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1319 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(ZeroDimensionalSpace TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic9 _ _ _ fact615 fact590 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(ZeroDimensionalSpace (sp50)) :=
  have _h1324 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1325 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic93 _ _ _ fact625 («conditional_rule.product-zero-dimensional» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  have _h1328 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1329 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : ¬(DiscreteTopology (sp50)) :=
  have _h1332 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  have _h1335 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1336 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  have _h1339 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1340 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(TopologyByExample.CountablyMetacompactSpace (sp50)) :=
  have _h1343 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic28 _ _ fact602 («conditional_rule.product-countably-metacompact-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(CountablyCompactSpace TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic0 _ _ fact603 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(CompactSpace TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic0 _ _ fact632 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(CompactSpace (sp50)) :=
  have _h1350 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1351 : Nonempty TopologyByExample.RayExtensionBernsteinCone := condition583
  propLogic93 _ _ _ fact633 («conditional_rule.product-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : ¬(ParacompactSpace TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic1 _ _ fact603 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(ParacompactSpace (sp50)) :=
  have _h1356 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic28 _ _ fact635 («conditional_rule.product-paracompact-second-factor» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : T0Space TopologyByExample.RayExtensionBernsteinCone :=
    TopologyByExample.RayExtensionBernsteinCone.t0Space

private theorem fact638 : ∀ s : Set TopologyByExample.RayExtensionBernsteinCone, s.Infinite → ∃ x,
    AccPt x (𝓟 s) :=
  propLogic3 _ _ fact589 (fun _ ↦ «conditional_rule.ultraconnected-implies-limit-point-compact» (X
    := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : ¬(T1Space TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic10 _ _ _ fact638 fact632 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : ¬(T2Space TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic1 _ _ fact639 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(T25Space TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic1 _ _ fact640 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic12 _ _ _ fact595 fact612 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic0 _ _ fact590 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic1 _ _ fact611 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.RayExtensionBernsteinCone) :=
    TopologyByExample.RayExtensionBernsteinCone.not_scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(DiscreteTopology TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic0 _ _ fact645 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(TotallyDisconnectedSpace TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic27 _ _ _ fact615 fact646 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(TotallySeparatedSpace TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic1 _ _ fact647 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic0 _ _ fact604 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RayExtensionBernsteinCone) :=
  propLogic8 _ _ _ fact615 fact590 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.RayExtensionBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(T0Space (sp57)) :=
  have _h1383 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1384 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : ¬(T1Space (sp57)) :=
  have _h1387 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1388 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : ¬(T2Space (sp57)) :=
  have _h1391 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1392 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : ¬(T25Space (sp57)) :=
  have _h1395 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1396 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp57)) :=
  have _h1399 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1400 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(RegularSpace (sp57)) :=
  have _h1403 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1404 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic93 _ _ _ fact478 («conditional_rule.product-regular» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(CompletelyRegularSpace (sp57)) :=
  have _h1407 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1408 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic93 _ _ _ fact481 («conditional_rule.product-completely-regular» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : NormalSpace (sp57) :=
  have _h1411 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic45 _ _ _ Shared03.fact596 fact483 («conditional_rule.product-indiscrete-left-normal» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(CompletelyNormalSpace (sp57)) :=
  have _h1414 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic28 _ _ fact474 («conditional_rule.product-completely-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(PerfectlyNormalSpace (sp57)) :=
  have _h1417 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic28 _ _ fact475 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RayExtensionRudinArc :=
  propLogic3 _ _ fact473 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : PreconnectedSpace TopologyByExample.RayExtensionRudinArc :=
  propLogic3 _ _ fact661 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : PreconnectedSpace (sp57) :=
  propLogic49 _ _ _ Shared03.fact615 fact662 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : TopologyByExample.PathPreconnectedSpace (sp57) :=
  propLogic49 _ _ _ Shared03.fact634 fact661 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.RayExtensionRudinArc :=
  propLogic49 _ _ _ fact473 fact491 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(∃ o : LinearOrder TopologyByExample.RayExtensionRudinArc,
    @OrderTopology TopologyByExample.RayExtensionRudinArc _ o.toPreorder) := by
  have h1433 : (∃ o : LinearOrder TopologyByExample.RayExtensionRudinArc, @OrderTopology
    TopologyByExample.RayExtensionRudinArc _ o.toPreorder) → (CompletelyNormalSpace
    TopologyByExample.RayExtensionRudinArc) := by
    let X : Type _ := TopologyByExample.RayExtensionRudinArc
    intro h1
    exact («conditional_rule.linearly-orderable-implies-completely-normal» (X := X) (h1 := h1) :
    CompletelyNormalSpace TopologyByExample.RayExtensionRudinArc)
  have h1432 : ¬(∃ o : LinearOrder TopologyByExample.RayExtensionRudinArc, @OrderTopology
    TopologyByExample.RayExtensionRudinArc _ o.toPreorder) := propLogic1 (CompletelyNormalSpace
    TopologyByExample.RayExtensionRudinArc) (∃ o : LinearOrder
    TopologyByExample.RayExtensionRudinArc, @OrderTopology TopologyByExample.RayExtensionRudinArc _
    o.toPreorder) fact474 h1433
  exact h1432

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(DiscreteTopology TopologyByExample.RayExtensionRudinArc) :=
  propLogic0 _ _ fact666 (fun _ ↦ «conditional_rule.discrete-implies-linearly-orderable» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RayExtensionRudinArc) :=
  propLogic10 _ _ _ fact492 fact667 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : TopologyByExample.ArcConnectedSpace (sp57) :=
  propLogic130 _ _ _ _ Shared03.fact695 fact665 fact668
    («conditional_rule.product-ultraconnected-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : LocallyConnectedSpace (sp57) :=
  propLogic49 _ _ _ Shared03.fact631 fact493 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : LocallyPathConnectedSpace (sp57) :=
  propLogic49 _ _ _ Shared03.fact630 fact492 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

private theorem condition672 : Nontrivial TopologyByExample.RayExtensionRudinArc := by
  have h1442 : Nontrivial TopologyByExample.RayExtensionRudinArc :=
    TopologyByExample.RayExtensionRudinArc.nontrivial
  exact h1442

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : TopologyByExample.LocallyArcConnectedSpace (sp57) :=
  have _h1443 : Nontrivial TopologyByExample.RayExtensionRudinArc := condition672
  propLogic131 _ _ _ _ fact665 fact491 Shared03.fact596
    («conditional_rule.product-indiscrete-locally-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : ¬(Subsingleton TopologyByExample.RayExtensionRudinArc) :=
  propLogic1 _ _ fact667 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic194 _ _ _ Shared03.fact597 fact674
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact675 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : TopologyByExample.StronglyConnectedSpace (sp57) :=
  propLogic49 _ _ _ Shared03.fact624 fact480 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp57)) :=
  have _h1454 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1455 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : ¬(TotallyDisconnectedSpace (sp57)) :=
  have _h1458 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1459 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(TotallySeparatedSpace (sp57)) :=
  have _h1462 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1463 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(ZeroDimensionalSpace TopologyByExample.RayExtensionRudinArc) :=
  propLogic9 _ _ _ fact493 fact475 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(ZeroDimensionalSpace (sp57)) :=
  have _h1468 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1469 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic93 _ _ _ fact681 («conditional_rule.product-zero-dimensional» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  have _h1472 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1473 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : ¬(DiscreteTopology (sp57)) :=
  have _h1476 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  have _h1479 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1480 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  have _h1483 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1484 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(TopologyByExample.CountablyMetacompactSpace (sp57)) :=
  have _h1487 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic28 _ _ fact509 («conditional_rule.product-countably-metacompact-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

private theorem fact688 : ¬(CountablyCompactSpace TopologyByExample.RayExtensionRudinArc) :=
  propLogic0 _ _ fact512 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(CompactSpace TopologyByExample.RayExtensionRudinArc) :=
  propLogic0 _ _ fact688 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(CompactSpace (sp57)) :=
  have _h1494 : Nonempty (WithTopology Bool ⊤) := condition415
  have _h1495 : Nonempty TopologyByExample.RayExtensionRudinArc := condition487
  propLogic93 _ _ _ fact689 («conditional_rule.product-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : ¬(ParacompactSpace (sp57)) :=
  have _h1498 : Nonempty (WithTopology Bool ⊤) := condition415
  propLogic28 _ _ fact513 («conditional_rule.product-paracompact-second-factor» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : T0Space TopologyByExample.RayExtensionRudinArc :=
    TopologyByExample.RayExtensionRudinArc.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : ∀ s : Set TopologyByExample.RayExtensionRudinArc, s.Infinite → ∃ x,
    AccPt x (𝓟 s) :=
  propLogic3 _ _ fact473 (fun _ ↦ «conditional_rule.ultraconnected-implies-limit-point-compact» (X
    := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : ¬(T1Space TopologyByExample.RayExtensionRudinArc) :=
  propLogic10 _ _ _ fact693 fact688 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.RayExtensionRudinArc)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(T2Space TopologyByExample.RayExtensionRudinArc) :=
  propLogic1 _ _ fact694 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(T25Space TopologyByExample.RayExtensionRudinArc) :=
  propLogic1 _ _ fact695 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RayExtensionRudinArc) :=
  propLogic12 _ _ _ fact480 fact674 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RayExtensionRudinArc) :=
  propLogic38 _ _ _ fact491 fact667 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RayExtensionRudinArc) :=
  propLogic103 _ _ _ _ _ fact692 fact483 fact493 fact474 (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-completely-normal» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(TotallyDisconnectedSpace TopologyByExample.RayExtensionRudinArc) :=
  propLogic9 _ _ _ fact662 fact667 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(TotallySeparatedSpace TopologyByExample.RayExtensionRudinArc) :=
  propLogic1 _ _ fact700 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.RayExtensionRudinArc) :=
  propLogic27 _ _ _ fact491 fact667 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RayExtensionRudinArc) :=
  propLogic0 _ _ fact475 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RayExtensionRudinArc) :=
  propLogic0 _ _ fact703 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.RayExtensionRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : T0Space (sp74) :=
  propLogic26 _ _ Shared03.fact784 («conditional_rule.closed-extension-t0» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition706 : Nonempty ℚ := by
  have h1527 : Nonempty ℚ := inferInstance
  exact h1527

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(T1Space (sp74)) :=
  have _h1528 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(T2Space (sp74)) :=
  have _h1531 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(T25Space (sp74)) :=
  propLogic1 _ _ fact708 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp74)) :=
  propLogic0 _ _ fact709 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(RegularSpace (sp74)) :=
  have _h1538 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(CompletelyRegularSpace (sp74)) :=
  propLogic0 _ _ fact711 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : PreirreducibleSpace (sp74) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : TopologyByExample.StronglyConnectedSpace (sp74) :=
  propLogic4 _ _ fact713 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : TopologyByExample.MetacompactSpace ℚ :=
  propLogic3 _ _ Shared03.fact778 (fun _ ↦ «conditional_rule.paracompact-implies-metacompact» (X :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : ¬(TopologyByExample.UltraconnectedSpace ℚ) :=
  propLogic10 _ _ _ fact715 Shared03.fact770 (fun _ _ ↦
    «conditional_rule.ultraconnected-metacompact-implies-compact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(TopologyByExample.UltraconnectedSpace (sp74)) :=
  propLogic23 _ _ fact716 («conditional_rule.closed-extension-ultraconnected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(NormalSpace (sp74)) :=
  propLogic8 _ _ _ fact714 fact717 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp74)))

private theorem fact719 : ¬(PreirreducibleSpace ℚ) :=
  propLogic38 _ _ _ Shared03.fact759 Shared03.fact1058 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X := (ℚ)))

private theorem fact720 : ¬(TopologyByExample.HereditarilyConnectedSpace ℚ) :=
  propLogic0 _ _ fact719 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (ℚ)))

private theorem fact721 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp74)) :=
  propLogic23 _ _ fact720 («conditional_rule.closed-extension-hereditarily-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(CompletelyNormalSpace (sp74)) :=
  propLogic2 _ _ _ fact713 fact721 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : ¬(PerfectlyNormalSpace (sp74)) :=
  have _h1563 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : TopologyByExample.PathPreconnectedSpace (sp74) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : PreconnectedSpace (sp74) :=
  propLogic3 _ _ fact724 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : ¬(TopologyByExample.ArcConnectedSpace (sp74)) :=
  have _h1570 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : LocallyPathConnectedSpace (sp74) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : LocallyConnectedSpace (sp74) :=
  propLogic3 _ _ fact727 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp74)) :=
  have _h1577 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : TopologyByExample.HasDispersionPoint (sp74) :=
  propLogic64 _ _ Shared03.fact786 («conditional_rule.closed-extension-dispersion-point» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : TopologyByExample.BiconnectedSpace (sp74) :=
  propLogic3 _ _ fact730 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp74)) :=
  propLogic1 _ _ fact707 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : ¬(TotallyDisconnectedSpace (sp74)) :=
  have _h1586 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(TotallySeparatedSpace (sp74)) :=
  have _h1589 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(ZeroDimensionalSpace (sp74)) :=
  have _h1592 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  propLogic23 _ _ Shared03.fact804 («conditional_rule.closed-extension-scattered» (X := (ℚ)))

private theorem fact737 : ¬(WeaklyLocallyCompactSpace (sp74)) :=
  propLogic23 _ _ Shared03.fact761 («conditional_rule.closed-extension-weakly-locally-compact» (X
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(DiscreteTopology (sp74)) :=
  propLogic0 _ _ fact737 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  propLogic0 _ _ fact708 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : Countable (sp74) :=
  propLogic26 _ _ Shared03.fact777 («conditional_rule.closed-extension-countable» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  propLogic8 _ _ _ fact740 fact736 (fun _ _ ↦
    «conditional_rule.completely-metrizable-countable-implies-scattered» (X := (sp74)))

private theorem fact742 : TopologyByExample.HasIsolatedPoint (sp74) :=
  propLogic25 _ («conditional_rule.closed-extension-isolated-point» (X := (ℚ)))

private theorem fact743 : ¬ IsMeagre (Set.univ : Set (sp74)) :=
  propLogic4 _ _ fact742 (fun _ ↦ «conditional_rule.isolated-point-implies-second-category» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : LindelofSpace ℚ :=
  propLogic4 _ _ Shared03.fact777 (fun _ ↦ «conditional_rule.countable-implies-lindelof» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : ¬(CountablyCompactSpace ℚ) :=
  propLogic7 _ _ _ fact744 Shared03.fact770 (fun _ _ ↦
    «conditional_rule.lindelof-countably-compact-implies-compact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : ¬(CountablyCompactSpace (sp74)) :=
  propLogic23 _ _ fact745 («conditional_rule.closed-extension-countably-compact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(TopologyByExample.CountablyMetacompactSpace (sp74)) :=
  propLogic75 _ _ _ _ fact743 fact713 fact746 (fun h1 _ _ ↦
    «conditional_rule.nonmeagre-hyperconnected-countably-metacompact-implies-countably-compact» (X
    := (sp74)) (h1 := h1))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : ¬(CompactSpace (sp74)) :=
  propLogic23 _ _ Shared03.fact770 («conditional_rule.closed-extension-compact» (X := (ℚ)))

private theorem fact749 : ¬(TopologyByExample.CountablyParacompactSpace (sp74)) :=
  propLogic39 _ _ _ fact713 fact746 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(ParacompactSpace (sp74)) :=
  propLogic1 _ _ fact749 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : TopologyByExample.ScatteredSpace
    TopologyByExample.RationalExtensionPlane :=
    TopologyByExample.RationalExtensionPlane.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : T0Space TopologyByExample.RationalExtensionPlane :=
  propLogic4 _ _ fact751 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : T0Space (sp32) :=
  propLogic138 _ _ _ fact752 Shared02.fact1115 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : TopologyByExample.SubmetrizableSpace
    TopologyByExample.RationalExtensionPlane :=
    TopologyByExample.RationalExtensionPlane.submetrizableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RationalExtensionPlane :=
  propLogic3 _ _ fact754 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : T25Space TopologyByExample.RationalExtensionPlane :=
  propLogic4 _ _ fact755 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : T2Space TopologyByExample.RationalExtensionPlane :=
  propLogic3 _ _ fact756 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : T1Space TopologyByExample.RationalExtensionPlane :=
  propLogic3 _ _ fact757 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : T1Space (sp32) :=
  propLogic138 _ _ _ fact758 Shared02.fact1105 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : T2Space (sp32) :=
  propLogic138 _ _ _ fact757 Shared02.fact1097 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : T25Space (sp32) :=
  propLogic138 _ _ _ fact756 Shared02.fact1131 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : TopologyByExample.FunctionallyHausdorffSpace (sp32) :=
  propLogic138 _ _ _ fact755 Shared02.fact1116 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TopologyByExample.SemiregularSpace
    TopologyByExample.RationalExtensionPlane) :=
    TopologyByExample.RationalExtensionPlane.not_semiregularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(RegularSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic0 _ _ fact763 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(RegularSpace (sp32)) :=
  propLogic100 _ _ _ fact764 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(CompletelyRegularSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic0 _ _ fact764 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic100 _ _ _ fact766 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : TopologicalSpace.SeparableSpace TopologyByExample.RationalExtensionPlane
    := TopologyByExample.RationalExtensionPlane.separableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ∃ s : Set TopologyByExample.RationalExtensionPlane, IsClosed s ∧
    IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s :=
    TopologyByExample.RationalExtensionPlane.exists_closed_discrete_continuum_le

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(NormalSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic102 _ _ _ fact768 fact769 (fun _ h2 ↦ «conditional_rule.jones-lemma-implies-not-normal»
    (X := (TopologyByExample.RationalExtensionPlane)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(NormalSpace (sp32)) :=
  propLogic100 _ _ _ fact770 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : ¬(CompletelyNormalSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic0 _ _ fact770 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : ¬(CompletelyNormalSpace (sp32)) :=
  propLogic100 _ _ _ fact772 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

private theorem fact774 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.RationalExtensionPlane) :=
  propLogic102 _ _ _ fact768 fact769 (fun _ h2 ↦
    «conditional_rule.jones-lemma-implies-not-countably-paracompact» (X :=
    (TopologyByExample.RationalExtensionPlane)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : ¬(PerfectlyNormalSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic1 _ _ fact774 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic100 _ _ _ fact775 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

private theorem condition777 : Nonempty TopologyByExample.RationalExtensionPlane := by
  have h1667 : Nonempty TopologyByExample.RationalExtensionPlane := inferInstance
  exact h1667

private theorem condition778 : Nonempty TopologyByExample.RudinDowker.Space := by
  have h1669 : Nonempty TopologyByExample.RudinDowker.Space := inferInstance
  exact h1669

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(PreconnectedSpace (sp32)) :=
  have _h1668 : Nonempty TopologyByExample.RationalExtensionPlane := condition777
  have _h1670 : Nonempty TopologyByExample.RudinDowker.Space := condition778
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  have _h1673 : Nonempty TopologyByExample.RationalExtensionPlane := condition777
  have _h1674 : Nonempty TopologyByExample.RudinDowker.Space := condition778
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic0 _ _ fact780 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : TotallyDisconnectedSpace TopologyByExample.RationalExtensionPlane :=
  propLogic41 _ _ _ fact751 fact758 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RationalExtensionPlane) :=
  propLogic0 _ _ fact764 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(DiscreteTopology TopologyByExample.RationalExtensionPlane) :=
  propLogic0 _ _ fact783 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ¬(LocallyConnectedSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic39 _ _ _ fact782 fact784 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : ¬(LocallyConnectedSpace (sp32)) :=
  propLogic100 _ _ _ fact785 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RationalExtensionPlane) :=
  propLogic39 _ _ _ fact751 fact784 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : ¬(LocallyPathConnectedSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic7 _ _ _ fact757 fact787 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic100 _ _ _ fact788 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic100 _ _ _ fact787 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  propLogic0 _ _ fact779 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact791 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  have _h1701 : Nonempty TopologyByExample.RationalExtensionPlane := condition777
  have _h1702 : Nonempty TopologyByExample.RudinDowker.Space := condition778
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RationalExtensionPlane :=
  propLogic4 _ _ fact782 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : TopologyByExample.TotallyPathDisconnectedSpace (sp32) :=
  propLogic138 _ _ _ fact794 Shared02.fact1121 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : TotallyDisconnectedSpace (sp32) :=
  propLogic138 _ _ _ fact782 Shared02.fact1130 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(TotallySeparatedSpace TopologyByExample.RationalExtensionPlane) :=
    TopologyByExample.RationalExtensionPlane.not_totallySeparatedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic100 _ _ _ fact797 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(ZeroDimensionalSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic48 _ _ _ fact752 fact797 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic100 _ _ _ fact799 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic97 _ _ _ Shared02.fact1109 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(DiscreteTopology (sp32)) :=
  propLogic100 _ _ _ fact784 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic100 _ _ _ fact783 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RationalExtensionPlane) :=
  propLogic0 _ _ fact783 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic100 _ _ _ fact804 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(TopologyByExample.CountablyMetacompactSpace (sp32)) :=
  propLogic97 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

private theorem fact807 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.RationalExtensionPlane) :=
    TopologyByExample.RationalExtensionPlane.not_pseudocompactSpace

private theorem fact808 : ¬(CountablyCompactSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic0 _ _ fact807 (fun _ ↦ «conditional_rule.countably-compact-implies-pseudocompact» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(CompactSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic0 _ _ fact808 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(CompactSpace (sp32)) :=
  propLogic100 _ _ _ fact809 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(ParacompactSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic1 _ _ fact774 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : ¬(ParacompactSpace (sp32)) :=
  propLogic100 _ _ _ fact811 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : TotallyDisconnectedSpace TopologyByExample.PuncturedKnasterKuratowskiFan
    := TopologyByExample.PuncturedKnasterKuratowskiFan.totallyDisconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : T1Space TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic3 _ _ fact813 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : T0Space TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic3 _ _ fact814 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : T0Space ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) :=
  propLogic138 _ _ _ Shared02.fact665 fact815 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : T0Space (sp7) :=
  propLogic49 _ _ _ Shared03.fact998 fact816 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : T1Space ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) :=
  propLogic138 _ _ _ Shared02.fact664 fact814 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : T1Space (sp7) :=
  propLogic49 _ _ _ Shared03.fact993 fact818 (fun _ _ ↦ «conditional_rule.product-t1.forward» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : TopologicalSpace.MetrizableSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : T2Space TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic4 _ _ fact820 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

private theorem fact822 : T2Space ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) :=
  propLogic138 _ _ _ Shared02.fact663 fact821 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : T2Space (sp7) :=
  propLogic49 _ _ _ Shared03.fact954 fact822 (fun _ _ ↦ «conditional_rule.product-t2.forward» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : TopologyByExample.SubmetrizableSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic4 _ _ fact820 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic3 _ _ fact824 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : T25Space TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic4 _ _ fact825 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : T25Space ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) :=
  propLogic138 _ _ _ Shared02.fact677 fact826 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : T25Space (sp7) :=
  propLogic49 _ _ _ Shared03.fact1002 fact827 (fun _ _ ↦ «conditional_rule.product-urysohn.forward»
    (X := (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) :=
  propLogic138 _ _ _ Shared02.fact666 fact825 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : TopologyByExample.FunctionallyHausdorffSpace (sp7) :=
  propLogic49 _ _ _ Shared03.fact978 fact829 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (TopologyByExample.Mysior)) (Y
    := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : RegularSpace TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic4 _ _ fact820 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : RegularSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) :=
  propLogic138 _ _ _ Shared02.fact670 fact831 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : RegularSpace (sp7) :=
  propLogic49 _ _ _ Shared03.fact991 fact832 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

private theorem condition834 : Nonempty TopologyByExample.Mysior := by
  have h1777 : Nonempty TopologyByExample.Mysior := ⟨TopologyByExample.Mysior.infty⟩
  exact h1777

private theorem condition835 : Nonempty TopologyByExample.NaturalsContinuumPower := by
  have h1780 : Nonempty TopologyByExample.NaturalsContinuumPower := inferInstance
  exact h1780

private theorem condition836 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := by
  have h1781 : Nonempty TopologyByExample.NaturalsContinuumPower := condition835
  let : Nonempty TopologyByExample.NaturalsContinuumPower := h1781
  have h1779 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := inferInstance
  exact h1779

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(CompletelyRegularSpace (sp7)) :=
  have _h1778 : Nonempty TopologyByExample.Mysior := condition834
  have _h1782 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic68 _ _ _ Shared03.fact973 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : ¬(NormalSpace (sp7)) :=
  have _h1785 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic28 _ _ Shared03.fact970 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(CompletelyNormalSpace (sp7)) :=
  have _h1788 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic28 _ _ Shared03.fact971 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(PerfectlyNormalSpace (sp7)) :=
  have _h1791 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic28 _ _ Shared03.fact964 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : ¬(PreconnectedSpace (sp7)) :=
  have _h1794 : Nonempty TopologyByExample.Mysior := condition834
  have _h1795 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic68 _ _ _ Shared00.fact698 («conditional_rule.product-connected» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(TopologyByExample.PathPreconnectedSpace (sp7)) :=
  have _h1798 : Nonempty TopologyByExample.Mysior := condition834
  have _h1799 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic68 _ _ _ Shared00.fact707 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic0 _ _ fact842 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(LocallyConnectedSpace (sp7)) :=
  have _h1804 : Nonempty TopologyByExample.Mysior := condition834
  have _h1805 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic68 _ _ _ Shared03.fact982 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : ¬(LocallyPathConnectedSpace (sp7)) :=
  have _h1808 : Nonempty TopologyByExample.Mysior := condition834
  have _h1809 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic68 _ _ _ Shared00.fact703 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic0 _ _ fact845 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(Subsingleton TopologyByExample.Mysior) :=
  propLogic1 _ _ Shared03.fact981 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(DiscreteTopology ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))) :=
  propLogic100 _ _ _ Shared02.fact662 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(Subsingleton ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))) :=
  propLogic1 _ _ fact848 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  propLogic194 _ _ _ fact847 fact849
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact850 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  have _h1824 : Nonempty TopologyByExample.Mysior := condition834
  have _h1825 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic68 _ _ _ Shared00.fact706 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic4 _ _ fact813 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

private theorem fact854 : TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) :=
  propLogic138 _ _ _ Shared02.fact676 fact853 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : TopologyByExample.TotallyPathDisconnectedSpace (sp7) :=
  propLogic49 _ _ _ Shared03.fact952 fact854 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X := (TopologyByExample.Mysior))
    (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

private theorem fact856 : TotallyDisconnectedSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) :=
  propLogic138 _ _ _ Shared02.fact675 fact813 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : TotallyDisconnectedSpace (sp7) :=
  propLogic49 _ _ _ Shared03.fact951 fact856 (fun _ _ ↦
    «conditional_rule.product-totally-disconnected.forward» (X := (TopologyByExample.Mysior)) (Y :=
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(TotallySeparatedSpace TopologyByExample.PuncturedKnasterKuratowskiFan)
    := TopologyByExample.PuncturedKnasterKuratowskiFan.not_totallySeparatedSpace

private theorem fact859 : ¬(TotallySeparatedSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))) :=
  propLogic97 _ _ _ fact858 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(TotallySeparatedSpace (sp7)) :=
  have _h1840 : Nonempty TopologyByExample.Mysior := condition834
  have _h1841 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic93 _ _ _ fact859 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(ZeroDimensionalSpace (sp7)) :=
  have _h1844 : Nonempty TopologyByExample.Mysior := condition834
  have _h1845 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic68 _ _ _ Shared00.fact715 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))) :=
  propLogic100 _ _ _ Shared02.fact673 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  have _h1850 : Nonempty TopologyByExample.Mysior := condition834
  have _h1851 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic93 _ _ _ fact862 («conditional_rule.product-scattered» (X := (TopologyByExample.Mysior))
    (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(DiscreteTopology (sp7)) :=
  have _h1854 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic28 _ _ Shared03.fact981 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  have _h1857 : Nonempty TopologyByExample.Mysior := condition834
  have _h1858 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic68 _ _ _ Shared00.fact687 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  have _h1861 : Nonempty TopologyByExample.Mysior := condition834
  have _h1862 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic68 _ _ _ Shared00.fact688 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

private theorem fact867 : ¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))) :=
  propLogic100 _ _ _ Shared02.fact659 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(TopologyByExample.CountablyMetacompactSpace (sp7)) :=
  have _h1867 : Nonempty TopologyByExample.Mysior := condition834
  propLogic28 _ _ fact867 («conditional_rule.product-countably-metacompact-second-factor» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(CompactSpace (sp7)) :=
  have _h1870 : Nonempty TopologyByExample.Mysior := condition834
  have _h1871 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic68 _ _ _ Shared03.fact961 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(ParacompactSpace (sp7)) :=
  have _h1874 : Nonempty ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)) := condition836
  propLogic28 _ _ Shared03.fact987 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Mysior)) (Y := ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : T0Space (sp34) :=
  propLogic138 _ _ _ fact752 Shared03.fact1132 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : T1Space (sp34) :=
  propLogic138 _ _ _ fact758 Shared03.fact1133 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : T2Space (sp34) :=
  propLogic138 _ _ _ fact757 Shared03.fact1112 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : T25Space (sp34) :=
  propLogic138 _ _ _ fact756 Shared03.fact1135 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : TopologyByExample.FunctionallyHausdorffSpace (sp34) :=
  propLogic138 _ _ _ fact755 Shared03.fact1124 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(RegularSpace (sp34)) :=
  propLogic100 _ _ _ fact764 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic100 _ _ _ fact766 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(NormalSpace (sp34)) :=
  propLogic100 _ _ _ fact770 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(CompletelyNormalSpace (sp34)) :=
  propLogic100 _ _ _ fact772 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic100 _ _ _ fact775 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

private theorem condition881 : Nonempty TopologyByExample.SolomonScattered := by
  have h1898 : Nonempty TopologyByExample.SolomonScattered := inferInstance
  exact h1898

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(PreconnectedSpace (sp34)) :=
  have _h1897 : Nonempty TopologyByExample.RationalExtensionPlane := condition777
  have _h1899 : Nonempty TopologyByExample.SolomonScattered := condition881
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  have _h1902 : Nonempty TopologyByExample.RationalExtensionPlane := condition777
  have _h1903 : Nonempty TopologyByExample.SolomonScattered := condition881
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic0 _ _ fact883 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : ¬(LocallyConnectedSpace (sp34)) :=
  propLogic100 _ _ _ fact785 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : ¬(LocallyPathConnectedSpace (sp34)) :=
  propLogic100 _ _ _ fact788 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic100 _ _ _ fact787 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic0 _ _ fact882 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic1 _ _ fact888 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  have _h1918 : Nonempty TopologyByExample.RationalExtensionPlane := condition777
  have _h1919 : Nonempty TopologyByExample.SolomonScattered := condition881
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : TopologyByExample.TotallyPathDisconnectedSpace (sp34) :=
  propLogic138 _ _ _ fact794 Shared03.fact1134 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : TotallyDisconnectedSpace (sp34) :=
  propLogic138 _ _ _ fact782 Shared03.fact1126 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic100 _ _ _ fact797 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic100 _ _ _ fact799 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : TopologyByExample.ScatteredSpace (sp34) :=
  propLogic138 _ _ _ fact751 Shared03.fact1115 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : ¬(DiscreteTopology (sp34)) :=
  propLogic100 _ _ _ fact784 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic100 _ _ _ fact783 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic100 _ _ _ fact804 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(TopologyByExample.CountablyMetacompactSpace (sp34)) :=
  propLogic97 _ _ _ Shared03.fact1121 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(CompactSpace (sp34)) :=
  propLogic100 _ _ _ fact809 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(ParacompactSpace (sp34)) :=
  propLogic100 _ _ _ fact811 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RationalExtensionPlane)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : TopologyByExample.HasClosedPoint (sp39) :=
  propLogic25 _ («conditional_rule.pathless-cone-has-closed-point» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : TopologyByExample.ScatteredSpace TopologyByExample.RationalSequence :=
    TopologyByExample.RationalSequence.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : T0Space TopologyByExample.RationalSequence :=
  propLogic4 _ _ fact903 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : T0Space (sp66) :=
  propLogic26 _ _ fact904 («conditional_rule.one-point-compactification-t0» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : T0Space (sp39) :=
  propLogic105 _ _ fact905 («conditional_rule.pathless-cone-t0» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : T0Space (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact902 Shared00.fact133 fact906
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : T2Space TopologyByExample.RationalSequence :=
    TopologyByExample.RationalSequence.instT2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : T1Space TopologyByExample.RationalSequence :=
  propLogic3 _ _ fact908 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : T1Space (sp66) :=
  propLogic26 _ _ fact909 («conditional_rule.one-point-compactification-t1» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : T1Space (sp39) :=
  propLogic105 _ _ fact910 («conditional_rule.pathless-cone-t1» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : T1Space (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact902 Shared03.fact411 fact911
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : WeaklyLocallyCompactSpace TopologyByExample.RationalSequence :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : T2Space (sp66) :=
  propLogic34 _ _ _ fact908 fact913 («conditional_rule.one-point-compactification-t2» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : T2Space (sp39) :=
  propLogic4 _ _ fact914 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : T2Space (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact902 Shared03.fact410 fact915
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : T25Space (sp66) :=
  propLogic37 _ _ _ fact908 fact913 («conditional_rule.one-point-compactification-urysohn» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : T25Space (sp39) :=
  propLogic105 _ _ fact917 («conditional_rule.pathless-cone-urysohn» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : T25Space (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact902 Shared00.fact682 fact918
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : CompletelyRegularSpace (sp66) :=
  propLogic30 _ _ _ _ fact908 fact913
    («conditional_rule.one-point-compactification-completely-regular-iff» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : TopologyByExample.FunctionallyHausdorffSpace (sp66) :=
  propLogic6 _ _ _ fact920 fact905 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : TopologyByExample.FunctionallyHausdorffSpace (sp39) :=
  propLogic105 _ _ fact921 («conditional_rule.pathless-cone-functionally-hausdorff» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : TopologyByExample.FunctionallyHausdorffSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact902 Shared00.fact673 fact922
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : RegularSpace (sp66) :=
  propLogic30 _ _ _ _ fact908 fact913 («conditional_rule.one-point-compactification-regular-iff» (X
    := (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : RegularSpace (sp39) :=
  propLogic105 _ _ fact924 («conditional_rule.pathless-cone-regular» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : RegularSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact902 Shared02.fact921 fact925
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : CompletelyRegularSpace (sp39) :=
  propLogic4 _ _ fact920 (fun _ ↦ «conditional_rule.pathless-cone-completely-regular» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : CompletelyRegularSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact902 Shared02.fact922 fact927
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : CompactSpace (sp66) :=
  propLogic25 _ («conditional_rule.one-point-compactification-compact» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : CompactSpace (sp39) :=
  propLogic14 _ _ fact929 («conditional_rule.pathless-cone-compact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : NormalSpace (sp39) :=
  propLogic6 _ _ _ fact930 fact915 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : NormalSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact902 Shared03.fact469 fact931
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : TopologicalSpace.SeparableSpace TopologyByExample.RationalSequence :=
    TopologyByExample.RationalSequence.instSeparableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ∃ s : Set TopologyByExample.RationalSequence, IsClosed s ∧ IsDiscrete s
    ∧ Cardinal.continuum ≤ Cardinal.mk s :=
    TopologyByExample.RationalSequence.exists_closed_discrete_continuum_le

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(NormalSpace TopologyByExample.RationalSequence) :=
  propLogic102 _ _ _ fact933 fact934 (fun _ h2 ↦ «conditional_rule.jones-lemma-implies-not-normal»
    (X := (TopologyByExample.RationalSequence)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(CompletelyNormalSpace (sp66)) :=
  propLogic28 _ _ fact935 («conditional_rule.one-point-compactification-not-completely-normal» (X
    := (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic32 _ _ fact936 («conditional_rule.pathless-cone-completely-normal-reflection» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 fact902 fact937
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact902 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : PreconnectedSpace (sp39) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : PreconnectedSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact902 Shared03.fact439 fact940
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : TopologyByExample.ScatteredSpace (sp66) :=
  propLogic26 _ _ fact903 («conditional_rule.one-point-compactification-scattered» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : TotallyDisconnectedSpace (sp66) :=
  propLogic41 _ _ _ fact942 fact910 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : TopologyByExample.TotallyPathDisconnectedSpace (sp66) :=
  propLogic4 _ _ fact943 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : TopologyByExample.TotallyPathDisconnectedSpace (sp39) :=
  propLogic4 _ _ fact944 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X := (sp66)))

private theorem fact946 : TotallySeparatedSpace TopologyByExample.RationalSequence :=
    TopologyByExample.RationalSequence.instTotallySeparatedSpace

private theorem fact947 : TotallyDisconnectedSpace TopologyByExample.RationalSequence :=
  propLogic3 _ _ fact946 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ZeroDimensionalSpace TopologyByExample.RationalSequence :=
  propLogic50 _ _ _ _ fact908 fact947 fact913 (fun _ _ _ ↦
    «conditional_rule.t2-totally-disconnected-weakly-locally-compact-implies-zero-dimensional» (X
    := (TopologyByExample.RationalSequence)))

private theorem fact949 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.RationalSequence) :=
  propLogic102 _ _ _ fact933 fact934 (fun _ h2 ↦
    «conditional_rule.jones-lemma-implies-not-countably-paracompact» (X :=
    (TopologyByExample.RationalSequence)) (h2 := h2))

private theorem fact950 : ¬(PerfectlyNormalSpace TopologyByExample.RationalSequence) :=
  propLogic1 _ _ fact949 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : ¬(LocallyConnectedSpace TopologyByExample.RationalSequence) :=
  propLogic38 _ _ _ fact948 fact950 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : ¬(LocallyConnectedSpace (sp66)) :=
  propLogic28 _ _ fact951 («conditional_rule.one-point-compactification-locally-connected» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(LocallyConnectedSpace (sp39)) :=
  propLogic32 _ _ fact952 («conditional_rule.pathless-cone-locally-connected-reflection» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(DiscreteTopology (sp39)) :=
  propLogic0 _ _ fact953 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp39)))

private theorem fact955 : ¬(Subsingleton (sp39)) :=
  propLogic1 _ _ fact954 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  propLogic2 _ _ _ fact945 fact955 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ¬(TopologyByExample.PathPreconnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact902 fact956 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact956 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(TopologyByExample.ArcConnectedSpace (sp3)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 fact902 fact958 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(LocallyConnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact902 fact953
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic1 _ _ fact953 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact902 fact961
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact961 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact902 fact963
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(PerfectlyNormalSpace (sp66)) :=
  propLogic28 _ _ fact950 («conditional_rule.one-point-compactification-perfectly-normal» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic32 _ _ fact965 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(IndiscreteTopology (sp39)) :=
  propLogic0 _ _ fact966 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  propLogic48 _ _ _ fact927 fact967 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic181 _ _ _ _ fact930 fact931 fact968 (fun _ _ _ ↦
    «conditional_rule.compact-normal-biconnected-implies-strongly-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact969 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp39)))

private theorem condition971 : Nontrivial TopologyByExample.LongLine := by
  have h2070 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h2070

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  have _h2071 : Nontrivial TopologyByExample.LongLine := condition971
  propLogic69 _ _ _ _ _ _ Shared03.fact413 fact902 Shared03.fact439 fact940 fact970
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLine)) (Y :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact972 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact902 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact902 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact902 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact902 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact902 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact902 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : ¬(DiscreteTopology (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact902 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact902 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact902 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (sp39)))

private theorem fact983 : SeqCompactSpace (sp66) :=
    TopologyByExample.RationalSequence.instSeqCompactSpaceOnePoint

private theorem fact984 : CountablyCompactSpace (sp66) :=
  propLogic3 _ _ fact983 (fun _ ↦ «conditional_rule.sequentially-compact-implies-countably-compact»
    (X := (sp66)))

private theorem fact985 : TopologyByExample.CountablyParacompactSpace (sp66) :=
  propLogic4 _ _ fact984 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : TopologyByExample.CountablyMetacompactSpace (sp66) :=
  propLogic3 _ _ fact985 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : TopologyByExample.CountablyMetacompactSpace (sp39) :=
  propLogic18 _ _ fact986 («conditional_rule.pathless-cone-countably-metacompact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : TopologyByExample.CountablyMetacompactSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact902 Shared03.fact449 fact987
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(CompactSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact902 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(ParacompactSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact902 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : T0Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared00.fact133 Shared03.fact1029
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(T1Space (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact1041
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(T2Space (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact1042
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(T25Space (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact1046
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(RegularSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : NormalSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact469 Shared03.fact1037
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact1012
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : PreconnectedSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact439 Shared03.fact1022
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact438 Shared03.fact1040
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TopologyByExample.ArcConnectedSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact1009
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : LocallyConnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact420 Shared03.fact1035
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : LocallyPathConnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact419 Shared03.fact1036
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact1034
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h2140 : Nontrivial TopologyByExample.LongLine := condition971
  propLogic69 _ _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact439 Shared03.fact1022
    Shared03.fact1032 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact1007 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(DiscreteTopology (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact449 Shared03.fact1025
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : ¬(CompactSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : ¬(ParacompactSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact1031 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : T0Space (sp63) :=
  propLogic137 _ _ _ Shared03.fact784 fact752 («conditional_rule.sum-t0» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : T1Space (sp63) :=
  propLogic137 _ _ _ Shared03.fact760 fact758 («conditional_rule.sum-t1» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : T2Space (sp63) :=
  propLogic137 _ _ _ Shared03.fact759 fact757 («conditional_rule.sum-t2» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : T25Space (sp63) :=
  propLogic137 _ _ _ Shared03.fact1060 fact756 («conditional_rule.sum-urysohn» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : TopologyByExample.FunctionallyHausdorffSpace (sp63) :=
  propLogic137 _ _ _ Shared03.fact1057 fact755 («conditional_rule.sum-functionally-hausdorff» (X :=
    (ℚ)) (Y := (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : ¬(RegularSpace (sp63)) :=
  propLogic93 _ _ _ fact764 («conditional_rule.sum-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(CompletelyRegularSpace (sp63)) :=
  propLogic93 _ _ _ fact766 («conditional_rule.sum-completely-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(NormalSpace (sp63)) :=
  propLogic93 _ _ _ fact770 («conditional_rule.sum-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(CompletelyNormalSpace (sp63)) :=
  propLogic93 _ _ _ fact772 («conditional_rule.sum-completely-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(PerfectlyNormalSpace (sp63)) :=
  propLogic93 _ _ _ fact775 («conditional_rule.sum-perfectly-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(PreconnectedSpace (sp63)) :=
  have _h2189 : Nonempty ℚ := condition706
  have _h2190 : Nonempty TopologyByExample.RationalExtensionPlane := condition777
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : ¬(TopologyByExample.PathPreconnectedSpace (sp63)) :=
  have _h2193 : Nonempty ℚ := condition706
  have _h2194 : Nonempty TopologyByExample.RationalExtensionPlane := condition777
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact1032 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(LocallyConnectedSpace (sp63)) :=
  propLogic93 _ _ _ fact785 («conditional_rule.sum-locally-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : ¬(LocallyPathConnectedSpace (sp63)) :=
  propLogic93 _ _ _ fact788 («conditional_rule.sum-locally-path-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic93 _ _ _ fact787 («conditional_rule.sum-locally-arc-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  propLogic0 _ _ fact1031 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic1 _ _ fact1037 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  have _h2209 : Nonempty ℚ := condition706
  have _h2210 : Nonempty TopologyByExample.RationalExtensionPlane := condition777
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : TopologyByExample.TotallyPathDisconnectedSpace (sp63) :=
  propLogic137 _ _ _ Shared03.fact1059 fact794 («conditional_rule.sum-totally-path-disconnected» (X
    := (ℚ)) (Y := (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : TotallyDisconnectedSpace (sp63) :=
  propLogic137 _ _ _ Shared03.fact786 fact782 («conditional_rule.sum-totally-disconnected» (X :=
    (ℚ)) (Y := (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(TotallySeparatedSpace (sp63)) :=
  propLogic93 _ _ _ fact797 («conditional_rule.sum-totally-separated» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(ZeroDimensionalSpace (sp63)) :=
  propLogic93 _ _ _ fact799 («conditional_rule.sum-zero-dimensional» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  propLogic68 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(DiscreteTopology (sp63)) :=
  propLogic93 _ _ _ fact784 («conditional_rule.sum-discrete» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic93 _ _ _ fact783 («conditional_rule.sum-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic93 _ _ _ fact804 («conditional_rule.sum-completely-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RationalExtensionPlane :=
    TopologyByExample.RationalExtensionPlane.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : TopologyByExample.CountablyMetacompactSpace (sp63) :=
  propLogic137 _ _ _ Shared03.fact1054 fact1048 («conditional_rule.sum-countably-metacompact» (X :=
    (ℚ)) (Y := (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(CompactSpace (sp63)) :=
  propLogic93 _ _ _ fact809 («conditional_rule.sum-compact» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(ParacompactSpace (sp63)) :=
  propLogic93 _ _ _ fact811 («conditional_rule.sum-paracompact» (X := (ℚ)) (Y :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : T0Space TopologyByExample.Pseudocircle := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : T0Space (sp40) :=
  propLogic5 _ _ _ Shared02.fact702 fact1052 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

private theorem condition1054 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := by
  have h2237 : Nonempty TopologyByExample.OmegaOneTailOmegaOne :=
    TopologyByExample.OmegaOneTailOmegaOne.nonempty
  exact h2237

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1055 : Nonempty TopologyByExample.Pseudocircle := by
  have h2239 : Nonempty TopologyByExample.Pseudocircle := inferInstance
  exact h2239

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(T1Space (sp40)) :=
  have _h2238 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2240 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact704 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(T2Space (sp40)) :=
  have _h2243 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2244 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact705 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : ¬(T25Space (sp40)) :=
  have _h2247 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2248 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact709 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  have _h2251 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2252 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact695 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(RegularSpace (sp40)) :=
  have _h2255 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2256 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact700 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(CompletelyRegularSpace (sp40)) :=
  have _h2259 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2260 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact687 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(NormalSpace TopologyByExample.Pseudocircle) :=
    TopologyByExample.Pseudocircle.not_normalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : ¬(NormalSpace (sp40)) :=
  have _h2263 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  propLogic28 _ _ fact1062 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(CompletelyNormalSpace TopologyByExample.Pseudocircle) :=
  propLogic0 _ _ fact1062 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ¬(CompletelyNormalSpace (sp40)) :=
  have _h2268 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  propLogic28 _ _ fact1064 («conditional_rule.product-completely-normal-second-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : ¬(PerfectlyNormalSpace (sp40)) :=
  have _h2271 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic28 _ _ Shared02.fact699 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : PreconnectedSpace TopologyByExample.Pseudocircle :=
    TopologyByExample.Pseudocircle.preconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : PreconnectedSpace (sp40) :=
  propLogic5 _ _ _ Shared02.fact689 fact1067 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.OmegaOneTailOmegaOne)) (Y
    := (TopologyByExample.Pseudocircle)))

private theorem fact1069 : AlexandrovDiscrete TopologyByExample.Pseudocircle := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : LocallyPathConnectedSpace TopologyByExample.Pseudocircle :=
  propLogic4 _ _ fact1069 (fun _ ↦ «conditional_rule.alexandrov-implies-locally-path-connected» (X
    := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : TopologyByExample.PathPreconnectedSpace TopologyByExample.Pseudocircle :=
  propLogic41 _ _ _ fact1067 fact1070 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : TopologyByExample.PathPreconnectedSpace (sp40) :=
  propLogic5 _ _ _ Shared02.fact688 fact1071 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

private theorem fact1073 : Finite TopologyByExample.Pseudocircle := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : TopologyByExample.ScatteredSpace TopologyByExample.Pseudocircle :=
  propLogic6 _ _ _ fact1073 fact1052 (fun _ _ ↦ «conditional_rule.finite-t0-implies-scattered» (X
    := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : TopologyByExample.ScatteredSpace (sp40) :=
  propLogic5 _ _ _ Shared02.fact701 fact1074 (fun _ _ ↦
    «conditional_rule.product-scattered.forward» (X := (TopologyByExample.OmegaOneTailOmegaOne)) (Y
    := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(DiscreteTopology (sp40)) :=
  have _h2288 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic28 _ _ Shared02.fact693 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

private theorem fact1077 : ¬(Subsingleton (sp40)) :=
  propLogic1 _ _ fact1076 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic8 _ _ _ fact1075 fact1077 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(LocallyConnectedSpace (sp40)) :=
  have _h2293 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2294 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact692 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(LocallyPathConnectedSpace (sp40)) :=
  have _h2297 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2298 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact697 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic0 _ _ fact1080 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.Pseudocircle) :=
    TopologyByExample.Pseudocircle.not_biconnected

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : ¬(Subsingleton TopologyByExample.Pseudocircle) :=
  propLogic1 _ _ fact1082 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic167 _ _ _ Shared02.fact694 fact1083
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact1084 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : Countable TopologyByExample.Pseudocircle :=
  propLogic3 _ _ fact1073 (fun _ ↦ «conditional_rule.finite-implies-countable» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : TopologyByExample.StronglyConnectedSpace TopologyByExample.Pseudocircle
    :=
  propLogic41 _ _ _ fact1067 fact1086 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : TopologyByExample.StronglyConnectedSpace (sp40) :=
  propLogic5 _ _ _ Shared02.fact685 fact1087 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  have _h2315 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2316 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact707 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(TotallyDisconnectedSpace (sp40)) :=
  have _h2319 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2320 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact706 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(TotallySeparatedSpace (sp40)) :=
  have _h2323 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2324 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact708 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(ZeroDimensionalSpace (sp40)) :=
  have _h2327 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2328 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact710 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  have _h2331 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2332 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact682 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  have _h2335 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2336 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact683 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : CompactSpace TopologyByExample.Pseudocircle :=
  propLogic3 _ _ fact1073 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic172 _ _ _ _ _ Shared02.fact691 fact1095
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(CompactSpace (sp40)) :=
  have _h2343 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1054
  have _h2344 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared02.fact679 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(ParacompactSpace (sp40)) :=
  have _h2347 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic28 _ _ Shared02.fact681 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : T0Space (sp31) :=
  propLogic5 _ _ _ Shared01.fact598 fact1052 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

private theorem condition1100 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := by
  have h2352 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.nonempty
  exact h2352

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(T1Space (sp31)) :=
  have _h2353 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2354 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact600 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(T2Space (sp31)) :=
  have _h2357 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2358 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact601 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(T25Space (sp31)) :=
  have _h2361 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2362 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact605 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  have _h2365 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2366 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact590 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(RegularSpace (sp31)) :=
  have _h2369 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2370 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact596 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(CompletelyRegularSpace (sp31)) :=
  have _h2373 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2374 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact581 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : ¬(NormalSpace (sp31)) :=
  have _h2377 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  propLogic28 _ _ fact1062 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(CompletelyNormalSpace (sp31)) :=
  have _h2380 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic28 _ _ Shared01.fact577 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(PerfectlyNormalSpace (sp31)) :=
  have _h2383 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic28 _ _ Shared01.fact592 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : PreconnectedSpace (sp31) :=
  propLogic5 _ _ _ Shared01.fact583 fact1067 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : TopologyByExample.PathPreconnectedSpace (sp31) :=
  propLogic5 _ _ _ Shared01.fact582 fact1071 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : TopologyByExample.ScatteredSpace (sp31) :=
  propLogic5 _ _ _ Shared01.fact597 fact1074 (fun _ _ ↦
    «conditional_rule.product-scattered.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(DiscreteTopology (sp31)) :=
  have _h2394 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic28 _ _ Shared01.fact588 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

private theorem fact1114 : ¬(Subsingleton (sp31)) :=
  propLogic1 _ _ fact1113 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic8 _ _ _ fact1112 fact1114 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : LocallyConnectedSpace TopologyByExample.Pseudocircle :=
  propLogic3 _ _ fact1070 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : LocallyConnectedSpace (sp31) :=
  propLogic5 _ _ _ Shared01.fact574 fact1116 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : ¬(LocallyPathConnectedSpace (sp31)) :=
  have _h2403 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2404 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact575 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic0 _ _ fact1118 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic167 _ _ _ Shared01.fact589 fact1083
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic1 _ _ fact1120 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : TopologyByExample.StronglyConnectedSpace (sp31) :=
  propLogic5 _ _ _ Shared01.fact579 fact1087 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  have _h2415 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2416 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact603 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(TotallyDisconnectedSpace (sp31)) :=
  have _h2419 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2420 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact602 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(TotallySeparatedSpace (sp31)) :=
  have _h2423 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2424 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact604 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(ZeroDimensionalSpace (sp31)) :=
  have _h2427 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2428 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact587 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  have _h2431 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2432 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact593 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  have _h2435 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2436 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact576 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic172 _ _ _ _ _ Shared01.fact586 fact1095
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(CompactSpace (sp31)) :=
  have _h2441 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition1100
  have _h2442 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic100 _ _ _ Shared01.fact573 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(ParacompactSpace (sp31)) :=
  have _h2445 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic28 _ _ Shared01.fact594 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RationalExtensionPlane) :=
  propLogic1 _ _ fact807 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RationalExtensionPlane) :=
  propLogic8 _ _ _ fact751 fact1132 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(Subsingleton TopologyByExample.RationalExtensionPlane) :=
  propLogic1 _ _ fact1133 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.RationalExtensionPlane)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard12
