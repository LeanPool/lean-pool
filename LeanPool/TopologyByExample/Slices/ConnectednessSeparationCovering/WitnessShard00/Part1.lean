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
public import LeanPool.TopologyByExample.Spaces.AppertSpace
public import LeanPool.TopologyByExample.Spaces.BaireSpace
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.BingPart01
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.CompleteErdos
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.DuncanSpace
public import LeanPool.TopologyByExample.Spaces.ErdosClosure
public import LeanPool.TopologyByExample.Spaces.ErdosNormExtension
public import LeanPool.TopologyByExample.Spaces.ErdosProfile
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RoyLattice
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

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard00

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bernstein) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := (TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := (TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := (TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone (ℕ → ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := (TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := (TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := (TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := (TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := (TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := (TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := (TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := (OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := (TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := (TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology
    Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := (TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := TopologyByExample.ClosedExtension (TopologyByExample.Appert)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := (ℕ → ℕ) ⊕ (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := TopologyByExample.UniformCone (TopologyByExample.Appert)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (ℚ) ⊕ (TopologyByExample.BingExampleH.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (TopologyByExample.Balogh.Bernstein) × (ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := (TopologyByExample.Balogh.Space) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := (TopologyByExample.Balogh.Space) ⊕ (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp76 := (TopologyByExample.LongLine) ⊕ (ℕ → ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp77 := (TopologyByExample.Balogh.Arcs) × (ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp78 := (TopologyByExample.Appert) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp79 := (ℕ → ℕ) ⊕ (CofiniteTopology ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp80 := (ℕ → ℕ) ⊕ (unitInterval)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : ¬(T0Space (sp66)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : ¬(T1Space (sp66)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : ¬(T2Space (sp66)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : ¬(T25Space (sp66)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : RegularSpace (sp66) :=
  propLogic137 _ _ _ Shared03.fact821 Shared02.fact86 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : CompletelyRegularSpace (sp66) :=
  propLogic137 _ _ _ Shared01.fact180 Shared02.fact78 («conditional_rule.sum-completely-regular» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : NormalSpace (sp66) :=
  propLogic137 _ _ _ Shared01.fact220 Shared02.fact84 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : CompletelyNormalSpace (sp66) :=
  propLogic137 _ _ _ Shared01.fact179 Shared02.fact76 («conditional_rule.sum-completely-normal» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(PerfectlyNormalSpace (sp66)) :=
  propLogic93 _ _ _ Shared02.fact85 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

private theorem condition10 : Nonempty ℝ := by
  have h23 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h23

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition11 : Nonempty (WithTopology Bool ⊤) := by
  have h26 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h26
  have h25 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h26
    exact (inferInstance))
  exact h25

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition12 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h24 : Nonempty ℝ := condition10
  let : Nonempty ℝ := h24
  have h27 : Nonempty (WithTopology Bool ⊤) := condition11
  let : Nonempty (WithTopology Bool ⊤) := h27
  have h22 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h22

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition13 : Nonempty TopologyByExample.Balogh.Space := by
  have h29 : Nonempty TopologyByExample.Balogh.Space := inferInstance
  exact h29

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(PreconnectedSpace (sp66)) :=
  have _h28 : Nonempty (ℝ × WithTopology Bool ⊤) := condition12
  have _h30 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  have _h33 : Nonempty (ℝ × WithTopology Bool ⊤) := condition12
  have _h34 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact15 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(LocallyConnectedSpace TopologyByExample.Balogh.Space) :=
  propLogic38 _ _ _ Shared02.fact77 Shared02.fact85 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(LocallyConnectedSpace (sp66)) :=
  propLogic93 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(LocallyPathConnectedSpace TopologyByExample.Balogh.Space) :=
  propLogic1 _ _ fact17 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(LocallyPathConnectedSpace (sp66)) :=
  propLogic93 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TopologyByExample.FullyT4Space TopologyByExample.Balogh.Space) :=
  propLogic1 _ _ Shared02.fact80 (fun _ ↦ «conditional_rule.fully-t4-implies-countably-paracompact»
    (X := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(DiscreteTopology TopologyByExample.Balogh.Space) :=
  propLogic0 _ _ fact21 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.Balogh.Space) :=
  propLogic39 _ _ _ Shared02.fact81 fact22 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic93 _ _ _ fact23 («conditional_rule.sum-locally-arc-connected» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic0 _ _ fact14 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(TopologyByExample.HasCountableDispersionSet (sp66)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic1 _ _ fact26 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  have _h61 : Nonempty (ℝ × WithTopology Bool ⊤) := condition12
  have _h62 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(TotallyDisconnectedSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(TotallySeparatedSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : ¬(ZeroDimensionalSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : ¬(DiscreteTopology (sp66)) :=
  propLogic93 _ _ _ fact22 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.Balogh.Space) :=
  propLogic0 _ _ Shared02.fact85 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X
    := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  propLogic93 _ _ _ fact35 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Balogh.Space) :=
  propLogic0 _ _ fact35 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  propLogic93 _ _ _ fact37 («conditional_rule.sum-completely-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(TopologyByExample.CountablyMetacompactSpace (sp66)) :=
  propLogic93 _ _ _ Shared02.fact79 («conditional_rule.sum-countably-metacompact» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(TopologyByExample.MetacompactSpace TopologyByExample.Balogh.Space) :=
  propLogic1 _ _ Shared02.fact79 (fun _ ↦
    «conditional_rule.metacompact-implies-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(SigmaCompactSpace TopologyByExample.Balogh.Space) :=
  propLogic39 _ _ _ Shared02.fact87 fact40 (fun _ _ ↦
    «conditional_rule.sigma-compact-t2-implies-metacompact» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(CompactSpace TopologyByExample.Balogh.Space) :=
  propLogic0 _ _ fact41 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(CompactSpace (sp66)) :=
  propLogic93 _ _ _ fact42 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(ParacompactSpace TopologyByExample.Balogh.Space) :=
  propLogic1 _ _ Shared02.fact80 (fun _ ↦
    «conditional_rule.paracompact-implies-countably-paracompact» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(ParacompactSpace (sp66)) :=
  propLogic93 _ _ _ fact44 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : T0Space (sp75) :=
  propLogic138 _ _ _ Shared02.fact82 Shared01.fact81 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : T1Space (sp75) :=
  propLogic138 _ _ _ Shared02.fact88 Shared01.fact67 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : T2Space (sp75) :=
  propLogic138 _ _ _ Shared02.fact87 Shared01.fact44 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : T25Space (sp75) :=
  propLogic138 _ _ _ Shared02.fact92 Shared00.fact965 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : TopologyByExample.FunctionallyHausdorffSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact83 Shared00.fact945
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Balogh.Space)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : RegularSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact86 Shared03.fact820 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : CompletelyRegularSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact78 Shared03.fact819 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : NormalSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact84 Shared01.fact216 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : CompletelyNormalSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact76 Shared01.fact178 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(PerfectlyNormalSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact85 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(PreconnectedSpace (sp75)) :=
  have _h119 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h120 : Nonempty ℝ := condition10
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Balogh.Space)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TopologyByExample.PathPreconnectedSpace (sp75)) :=
  have _h123 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h124 : Nonempty ℝ := condition10
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Balogh.Space))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(TopologyByExample.ArcConnectedSpace (sp75)) :=
  propLogic0 _ _ fact57 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(LocallyConnectedSpace (sp75)) :=
  propLogic100 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(LocallyPathConnectedSpace (sp75)) :=
  propLogic100 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp75)) :=
  propLogic100 _ _ _ fact23 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : ¬(TopologyByExample.BiconnectedSpace (sp75)) :=
  propLogic0 _ _ fact56 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp75)) :=
  propLogic97 _ _ _ Shared00.fact962 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic12 _ _ _ fact47 fact63 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(TopologyByExample.StronglyConnectedSpace (sp75)) :=
  have _h141 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h142 : Nonempty ℝ := condition10
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : ¬(TotallyDisconnectedSpace (sp75)) :=
  propLogic97 _ _ _ Shared00.fact961 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : ¬(TotallySeparatedSpace (sp75)) :=
  propLogic97 _ _ _ Shared00.fact963 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : ¬(ZeroDimensionalSpace (sp75)) :=
  propLogic97 _ _ _ Shared01.fact237 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  propLogic97 _ _ _ Shared01.fact79 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(DiscreteTopology (sp75)) :=
  propLogic100 _ _ _ fact22 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : ¬(TopologicalSpace.MetrizableSpace (sp75)) :=
  propLogic100 _ _ _ fact35 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  propLogic100 _ _ _ fact37 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : ¬(TopologyByExample.CountablyMetacompactSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact79 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(CompactSpace (sp75)) :=
  propLogic100 _ _ _ fact42 («conditional_rule.sum-compact» (X := (TopologyByExample.Balogh.Space))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(ParacompactSpace (sp75)) :=
  propLogic100 _ _ _ fact44 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : ¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact353
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(T0Space (sp1)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact76 fact77 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact354
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(T1Space (sp1)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact76 fact79 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact355
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(T2Space (sp1)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact76 fact81 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact356
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(T25Space (sp1)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact76 fact83 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic114 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact357
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic122 _ _ _ _ _ Shared02.fact63 fact76 fact85
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic72 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact367 Shared02.fact1027
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : RegularSpace (sp1) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact68 fact87
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic70 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact347 Shared02.fact1028
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : CompletelyRegularSpace (sp1) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact57 fact89
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic72 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact364 Shared02.fact1047
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : NormalSpace (sp1) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact54 fact91
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic70 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact345 Shared02.fact1026
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : CompletelyNormalSpace (sp1) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact53 fact93
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact50
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

private theorem fact96 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic70 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact352 Shared02.fact1029
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : PreconnectedSpace (sp1) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact41 fact96
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact365
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(TopologyByExample.PathPreconnectedSpace (sp1)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact76 fact98 («conditional_rule.wedge-path-connected» (X
    := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))

private theorem fact100 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic114 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact340
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(TopologyByExample.ArcConnectedSpace (sp1)) :=
  propLogic122 _ _ _ _ _ Shared02.fact63 fact76 fact100 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic74 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared02.fact1032
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(LocallyConnectedSpace (sp1)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact76 fact102 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact362
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact76 fact104
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact360
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay))) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact76 fact106
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

private theorem condition108 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := by
  have h231 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := inferInstance
  exact h231

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  have _h232 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := condition108
  propLogic69 _ _ _ _ _ _ Shared03.fact358 Shared02.fact1040 Shared03.fact352 Shared02.fact1029
    Shared03.fact359 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic1 _ _ fact109 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

private theorem condition111 : Nontrivial TopologyByExample.Balogh.Arcs := by
  have h235 : Nontrivial TopologyByExample.Balogh.Arcs := inferInstance
  exact h235

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  have _h236 : Nontrivial TopologyByExample.Balogh.Arcs := condition111
  propLogic69 _ _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact41 fact96 fact110
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact112 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact70
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact72
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact71
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact73
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact75
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact69 («conditional_rule.wedge-scattered»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(DiscreteTopology (sp1)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact59 («conditional_rule.wedge-discrete»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact51
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact52
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(TopologyByExample.CountablyMetacompactSpace (sp1)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact45
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(CompactSpace (sp1)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact48 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(ParacompactSpace (sp1)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact76 Shared02.fact67
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared00.fact162 Shared02.fact1055
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : T0Space (sp3) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact60 fact127
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : T1Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared00.fact167 Shared02.fact1038
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : T1Space (sp3) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact55 fact129
    («conditional_rule.wedge-t1» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared00.fact176 Shared02.fact1046
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : T2Space (sp3) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact40 fact131
    («conditional_rule.wedge-t2» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : T25Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared00.fact192 Shared02.fact1057
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : T25Space (sp3) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact74 fact133
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared00.fact163 Shared02.fact1036
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : TopologyByExample.FunctionallyHausdorffSpace (sp3) :=
  propLogic152 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact61 fact135
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : RegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared03.fact366 Shared02.fact1027
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : RegularSpace (sp3) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact68 fact137
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared03.fact346 Shared02.fact1028
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : CompletelyRegularSpace (sp3) :=
  propLogic152 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact57 fact139
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared03.fact363 Shared02.fact1047
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : NormalSpace (sp3) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact54 fact141
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared03.fact344 Shared02.fact1026
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : CompletelyNormalSpace (sp3) :=
  propLogic152 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact53 fact143
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact50
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : PreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared03.fact351 Shared02.fact1029
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : PreconnectedSpace (sp3) :=
  propLogic152 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact41 fact146
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(TopologyByExample.PathPreconnectedSpace (sp3)) :=
  propLogic154 _ _ _ _ _ Shared02.fact63 fact126 fact148 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))

private theorem fact150 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(TopologyByExample.ArcConnectedSpace (sp3)) :=
  propLogic155 _ _ _ _ _ Shared02.fact63 fact126 fact150 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared02.fact1032
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(LocallyConnectedSpace (sp3)) :=
  propLogic154 _ _ _ _ _ Shared02.fact63 fact126 fact152
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic154 _ _ _ _ _ Shared02.fact63 fact126 fact154
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

private theorem fact156 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic154 _ _ _ _ _ Shared02.fact63 fact126 fact156
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))) :=
  have _h331 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := condition108
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared02.fact1040 Shared03.fact351 Shared02.fact1029
    Shared00.fact174 («conditional_rule.wedge-not-biconnected-left» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic1 _ _ fact158 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  have _h334 : Nontrivial TopologyByExample.Balogh.Arcs := condition111
  propLogic69 _ _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact41 fact146 fact159
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact160 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact70
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact72
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact71
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact73
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact75
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact69
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : ¬(DiscreteTopology (sp3)) :=
  propLogic156 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact59 («conditional_rule.wedge-discrete»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact51
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic156 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact52
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : ¬(TopologyByExample.CountablyMetacompactSpace (sp3)) :=
  propLogic156 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact45
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : ¬(CompactSpace (sp3)) :=
  propLogic156 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact48 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(ParacompactSpace (sp3)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact126 Shared02.fact67
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(T0Space (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared01.fact1194
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(T1Space (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared01.fact1196
    («conditional_rule.wedge-t1» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(T2Space (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared01.fact1197
    («conditional_rule.wedge-t2» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(T25Space (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared01.fact1198
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic122 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared01.fact1176
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : RegularSpace (sp0) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact68 Shared01.fact1192
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : CompletelyRegularSpace (sp0) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact57 Shared01.fact1168
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : NormalSpace (sp0) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact54 Shared01.fact1187
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : CompletelyNormalSpace (sp0) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact53 Shared01.fact1161
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact50
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : PreconnectedSpace (sp0) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact41 Shared01.fact1171
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact43 Shared01.fact1189
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(TopologyByExample.ArcConnectedSpace (sp0)) :=
  propLogic122 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared01.fact1157
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(LocallyConnectedSpace (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared01.fact1181
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared01.fact1183
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared01.fact1179
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic1 _ _ Shared02.fact510 (fun _ ↦
    «conditional_rule.ultraconnected-implies-strongly-connected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) :=
  propLogic73 _ _ _ _ _ Shared02.fact498 Shared03.fact389 fact190
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))

private theorem fact192 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) :=
  propLogic141 _ _ _ _ Shared01.fact1189 Shared01.fact1183 fact191 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  have _h401 : Nontrivial TopologyByExample.Balogh.Arcs := condition111
  propLogic69 _ _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact41 Shared01.fact1171
    fact192 («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.Balogh.Arcs))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic1 _ _ fact193 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact70
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact72
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact71
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact73
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact75
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact69
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(DiscreteTopology (sp0)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact59
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact51
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact52
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact45
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(CompactSpace (sp0)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact48
    («conditional_rule.wedge-compact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(ParacompactSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared01.fact1177 Shared02.fact67
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(T0Space ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))) :=
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(T0Space (sp31)) :=
  propLogic157 _ _ _ fact207 («conditional_rule.sum-t0» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))

private theorem fact209 : ¬(T1Space ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))) :=
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(T1Space (sp31)) :=
  propLogic157 _ _ _ fact209 («conditional_rule.sum-t1» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))

private theorem fact211 : ¬(T2Space ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))) :=
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : ¬(T2Space (sp31)) :=
  propLogic157 _ _ _ fact211 («conditional_rule.sum-t2» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(T25Space ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))) :=
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : ¬(T25Space (sp31)) :=
  propLogic157 _ _ _ fact213 («conditional_rule.sum-urysohn» (X := (TopologyByExample.Balogh.Arcs))
    (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))

private theorem fact215 : ¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))) :=
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic157 _ _ _ fact215 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : RegularSpace ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤)) :=
  propLogic138 _ _ _ Shared03.fact366 Shared03.fact704 («conditional_rule.sum-regular» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : RegularSpace (sp31) :=
  propLogic158 _ _ _ Shared02.fact68 fact217 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : CompletelyRegularSpace ((OnePoint TopologyByExample.LongRay) ⊕
    (WithTopology Bool ⊤)) :=
  propLogic138 _ _ _ Shared03.fact346 Shared03.fact681 («conditional_rule.sum-completely-regular»
    (X := (OnePoint TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : CompletelyRegularSpace (sp31) :=
  propLogic158 _ _ _ Shared02.fact57 fact219 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : NormalSpace ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤)) :=
  propLogic138 _ _ _ Shared03.fact363 Shared03.fact696 («conditional_rule.sum-normal» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : NormalSpace (sp31) :=
  propLogic158 _ _ _ Shared02.fact54 fact221 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : CompletelyNormalSpace ((OnePoint TopologyByExample.LongRay) ⊕
    (WithTopology Bool ⊤)) :=
  propLogic138 _ _ _ Shared03.fact344 Shared03.fact676 («conditional_rule.sum-completely-normal» (X
    := (OnePoint TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : CompletelyNormalSpace (sp31) :=
  propLogic158 _ _ _ Shared02.fact53 fact223 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact50 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

private theorem condition226 : Nonempty TopologyByExample.Balogh.Arcs := by
  have h468 : Nonempty TopologyByExample.Balogh.Arcs := inferInstance
  exact h468

private theorem condition227 : Nonempty (OnePoint TopologyByExample.LongRay) := by
  have h471 : Nonempty (OnePoint TopologyByExample.LongRay) := inferInstance
  exact h471

private theorem condition228 : Nonempty ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤)) := by
  have h472 : Nonempty (OnePoint TopologyByExample.LongRay) := condition227
  let : Nonempty (OnePoint TopologyByExample.LongRay) := h472
  have h470 : Nonempty ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤)) :=
    inferInstance
  exact h470

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : ¬(PreconnectedSpace (sp31)) :=
  have _h469 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h473 : Nonempty ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤)) :=
    condition228
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : ¬(TopologyByExample.PathPreconnectedSpace (sp31)) :=
  have _h476 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h477 : Nonempty ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤)) :=
    condition228
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Balogh.Arcs))
    (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic0 _ _ fact230 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp31)))

private theorem fact232 : LocallyConnectedSpace ((OnePoint TopologyByExample.LongRay) ⊕
    (WithTopology Bool ⊤)) :=
  propLogic138 _ _ _ Shared00.fact178 Shared03.fact631 («conditional_rule.sum-locally-connected» (X
    := (OnePoint TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : LocallyConnectedSpace (sp31) :=
  propLogic158 _ _ _ Shared02.fact66 fact232 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.LongRay) ⊕
    (WithTopology Bool ⊤))) :=
  propLogic100 _ _ _ Shared03.fact361 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic157 _ _ _ fact234 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

private theorem fact236 : ¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))) :=
  propLogic100 _ _ _ Shared00.fact177 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic157 _ _ _ fact236 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic0 _ _ fact229 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic8 _ _ _ fact233 fact230 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(TopologyByExample.StronglyConnectedSpace (sp31)) :=
  have _h498 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h499 : Nonempty ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤)) :=
    condition228
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact72 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact71 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact73 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact244 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact75 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact69 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(DiscreteTopology (sp31)) :=
  propLogic159 _ _ _ Shared02.fact59 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact51 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact52 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : ¬(TopologyByExample.CountablyMetacompactSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact45 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(CompactSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact48 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : ¬(ParacompactSpace (sp31)) :=
  propLogic159 _ _ _ Shared02.fact67 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology
    Bool ⊤))))

private theorem fact252 : T0Space ((OnePoint TopologyByExample.LongRay) × (ℕ)) :=
  propLogic5 _ _ _ Shared00.fact162 Shared02.fact261 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : T0Space (sp41) :=
  propLogic158 _ _ _ Shared02.fact60 fact252 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem fact254 : T1Space ((OnePoint TopologyByExample.LongRay) × (ℕ)) :=
  propLogic5 _ _ _ Shared00.fact167 Shared02.fact274 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : T1Space (sp41) :=
  propLogic158 _ _ _ Shared02.fact55 fact254 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem fact256 : T2Space ((OnePoint TopologyByExample.LongRay) × (ℕ)) :=
  propLogic5 _ _ _ Shared00.fact176 Shared02.fact273 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : T2Space (sp41) :=
  propLogic158 _ _ _ Shared02.fact40 fact256 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem fact258 : T25Space ((OnePoint TopologyByExample.LongRay) × (ℕ)) :=
  propLogic5 _ _ _ Shared00.fact192 Shared02.fact279 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : T25Space (sp41) :=
  propLogic158 _ _ _ Shared02.fact74 fact258 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem fact260 : TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.LongRay) × (ℕ)) :=
  propLogic5 _ _ _ Shared00.fact163 Shared02.fact262 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : TopologyByExample.FunctionallyHausdorffSpace (sp41) :=
  propLogic158 _ _ _ Shared02.fact61 fact260 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : RegularSpace ((OnePoint TopologyByExample.LongRay) × (ℕ)) :=
  propLogic5 _ _ _ Shared03.fact366 Shared03.fact703 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : RegularSpace (sp41) :=
  propLogic158 _ _ _ Shared02.fact68 fact262 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem fact264 : CompletelyRegularSpace ((OnePoint TopologyByExample.LongRay) × (ℕ)) :=
  propLogic5 _ _ _ Shared03.fact346 Shared03.fact679 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : CompletelyRegularSpace (sp41) :=
  propLogic158 _ _ _ Shared02.fact57 fact264 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem condition266 : Nonempty ℕ := by
  have h554 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h554
  have h553 : Nonempty ℕ := (by
    let X := ℕ
    let h_infinite := h554
    exact (inferInstance))
  exact h553

private theorem fact267 : NormalSpace ((OnePoint TopologyByExample.LongRay) × (ℕ)) :=
  have _h555 : Nonempty ℕ := condition266
  propLogic45 _ _ _ Shared03.fact669 Shared03.fact363
    («conditional_rule.product-with-discrete-second-factor-normal» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : NormalSpace (sp41) :=
  propLogic158 _ _ _ Shared02.fact54 fact267 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem fact269 : CompletelyNormalSpace ((OnePoint TopologyByExample.LongRay) × (ℕ)) :=
  have _h560 : Nonempty ℕ := condition266
  propLogic43 _ _ _ Shared03.fact669 Shared03.fact344
    («conditional_rule.product-with-discrete-second-factor-completely-normal» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : CompletelyNormalSpace (sp41) :=
  propLogic158 _ _ _ Shared02.fact53 fact269 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact50 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem condition272 : Nonempty ((OnePoint TopologyByExample.LongRay) × (ℕ)) := by
  have h568 : Nonempty (OnePoint TopologyByExample.LongRay) := condition227
  let : Nonempty (OnePoint TopologyByExample.LongRay) := h568
  have h569 : Nonempty ℕ := condition266
  let : Nonempty ℕ := h569
  have h567 : Nonempty ((OnePoint TopologyByExample.LongRay) × (ℕ)) := inferInstance
  exact h567

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(PreconnectedSpace (sp41)) :=
  have _h566 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h570 : Nonempty ((OnePoint TopologyByExample.LongRay) × (ℕ)) := condition272
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  have _h573 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h574 : Nonempty ((OnePoint TopologyByExample.LongRay) × (ℕ)) := condition272
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Balogh.Arcs))
    (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic0 _ _ fact274 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : LocallyConnectedSpace ((OnePoint TopologyByExample.LongRay) × (ℕ)) :=
  propLogic5 _ _ _ Shared00.fact178 Shared02.fact265 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : LocallyConnectedSpace (sp41) :=
  propLogic158 _ _ _ Shared02.fact66 fact276 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem fact278 : ¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (ℕ))) :=
  have _h584 : Nonempty (OnePoint TopologyByExample.LongRay) := condition227
  have _h585 : Nonempty ℕ := condition266
  propLogic100 _ _ _ Shared03.fact361 («conditional_rule.product-locally-path-connected» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic157 _ _ _ fact278 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem fact280 : ¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.LongRay) × (ℕ))) :=
  propLogic0 _ _ fact278 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := ((OnePoint
    TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic157 _ _ _ fact280 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic0 _ _ fact273 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact72 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic12 _ _ _ fact255 fact283 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  have _h599 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h600 : Nonempty ((OnePoint TopologyByExample.LongRay) × (ℕ)) := condition272
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact71 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact73 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact75 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact69 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(DiscreteTopology (sp41)) :=
  propLogic159 _ _ _ Shared02.fact59 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact51 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact52 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : ¬(TopologyByExample.CountablyMetacompactSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact45 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : ¬(CompactSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact48 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(ParacompactSpace (sp41)) :=
  propLogic159 _ _ _ Shared02.fact67 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((OnePoint TopologyByExample.LongRay) × (ℕ))))

private theorem fact296 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic4 _ _ Shared02.fact121 (fun _ ↦ «conditional_rule.closed-extension-has-closed-point» (X
    := (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact297 : T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic14 _ _ Shared02.fact122 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : T0Space (sp5) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact122 fact297
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition299 : Nonempty TopologyByExample.BernsteinPlane.carrier := by
  have h630 : Nonempty TopologyByExample.BernsteinPlane.carrier := inferInstance
  exact h630

private theorem fact300 : ¬(T1Space (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  have _h631 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(T1Space (sp5)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 fact296 fact300 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact302 : ¬(T2Space (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  have _h636 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(T2Space (sp5)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 fact296 fact302 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact304 : ¬(T25Space (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic1 _ _ fact302 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : ¬(T25Space (sp5)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 fact296 fact304 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact306 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic0 _ _ fact304 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic155 _ _ _ _ _ Shared02.fact121 fact296 fact306
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact308 : ¬(RegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  have _h649 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(RegularSpace (sp5)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 fact296 fact308 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact310 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic0 _ _ fact308 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic155 _ _ _ _ _ Shared02.fact121 fact296 fact310
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact312 : PreirreducibleSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact313 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic4 _ _ fact312 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact314 : TopologyByExample.MetacompactSpace
    TopologyByExample.BernsteinPlane.carrier :=
  propLogic3 _ _ Shared02.fact107 (fun _ ↦ «conditional_rule.paracompact-implies-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact315 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.BernsteinPlane.carrier) :=
  propLogic10 _ _ _ fact314 Shared02.fact102 (fun _ _ ↦
    «conditional_rule.ultraconnected-metacompact-implies-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact316 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic13 _ _ fact315 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact317 : ¬(NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic8 _ _ _ fact313 fact316 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : ¬(NormalSpace (sp5)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 fact296 fact317 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact319 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.BernsteinPlane.carrier) :=
  propLogic0 _ _ Shared02.fact127 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact320 : ¬(TopologyByExample.HereditarilyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic13 _ _ fact319 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact321 : ¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic2 _ _ _ fact312 fact320 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic155 _ _ _ _ _ Shared02.fact121 fact296 fact321
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact323 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  have _h680 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 fact296 fact323
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact325 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact326 : PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic3 _ _ fact325 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : PreconnectedSpace (sp5) :=
  propLogic152 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact113 fact326
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(TopologyByExample.PathPreconnectedSpace (sp5)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic156 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact330 : LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact331 : LocallyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic3 _ _ fact330 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : LocallyConnectedSpace (sp5) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact123 fact331
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  propLogic8 _ _ _ fact332 fact335 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic8 _ _ _ fact332 fact328 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic1 _ _ fact300 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 fact296 fact338
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(DiscreteTopology (sp5)) :=
  propLogic156 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact345 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic0 _ _ fact302 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 fact296 fact345 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic156 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact348 : TopologyByExample.HasIsolatedPoint (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier)) :=
  propLogic25 _ («conditional_rule.closed-extension-isolated-point» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact349 : ¬ IsMeagre (Set.univ : Set (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic4 _ _ fact348 (fun _ ↦ «conditional_rule.isolated-point-implies-second-category» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact350 : ¬(CountablyCompactSpace TopologyByExample.BernsteinPlane.carrier) :=
  propLogic7 _ _ _ Shared02.fact126 Shared02.fact102 (fun _ _ ↦
    «conditional_rule.lindelof-countably-compact-implies-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : ¬(CountablyCompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic13 _ _ fact350 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact352 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic75 _ _ _ _ fact349 fact312 fact351 (fun h1 _ _ ↦
    «conditional_rule.nonmeagre-hyperconnected-countably-metacompact-implies-countably-compact» (X
    := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))) (h1 := h1))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(TopologyByExample.CountablyMetacompactSpace (sp5)) :=
  propLogic155 _ _ _ _ _ Shared02.fact121 fact296 fact352
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : ¬(CompactSpace (sp5)) :=
  propLogic156 _ _ _ _ _ Shared02.fact121 fact296 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact355 : ¬(TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic39 _ _ _ fact312 fact351 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact356 : ¬(ParacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) :=
  propLogic1 _ _ fact355 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(ParacompactSpace (sp5)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 fact296 fact356 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))

private theorem fact358 : TopologyByExample.HasClosedPoint (sp27) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.Balogh.Arcs))
    (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(T0Space (sp10)) :=
  propLogic47 _ _ fact358 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(T1Space (sp10)) :=
  propLogic1 _ _ fact359 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(T2Space (sp10)) :=
  propLogic1 _ _ fact360 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : ¬(T25Space (sp10)) :=
  propLogic1 _ _ fact361 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic0 _ _ fact362 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : RegularSpace (sp27) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact68 Shared03.fact366
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : RegularSpace (sp10) :=
  propLogic81 _ _ _ fact358 fact364 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : CompletelyRegularSpace (sp27) :=
  propLogic161 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact57 Shared03.fact346
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : CompletelyRegularSpace (sp10) :=
  propLogic61 _ _ _ fact358 fact366 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : NormalSpace (sp27) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact54 Shared03.fact363
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : NormalSpace (sp10) :=
  propLogic81 _ _ _ fact358 fact368 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : CompletelyNormalSpace (sp27) :=
  propLogic161 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact53 Shared03.fact344
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : CompletelyNormalSpace (sp10) :=
  propLogic61 _ _ _ fact358 fact370 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact50
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic84 _ _ _ fact358 fact372 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : PreconnectedSpace (sp27) :=
  propLogic161 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact41 Shared03.fact351
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : PreconnectedSpace (sp10) :=
  propLogic61 _ _ _ fact358 fact374 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : ¬(TopologyByExample.PathPreconnectedSpace (sp27)) :=
  propLogic163 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(TopologyByExample.PathPreconnectedSpace (sp10)) :=
  propLogic84 _ _ _ fact358 fact376 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic24 _ _ fact358 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : LocallyConnectedSpace (sp27) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact66 Shared00.fact178
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : LocallyConnectedSpace (sp10) :=
  propLogic81 _ _ _ fact358 fact379 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic163 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic84 _ _ _ fact358 fact381
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic47 _ _ fact358 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  propLogic24 _ _ fact358 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact384 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic47 _ _ fact358 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic47 _ _ fact358 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic0 _ _ fact387 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic1 _ _ fact388 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic47 _ _ fact358 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic0 _ _ fact359 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : ¬(DiscreteTopology (sp10)) :=
  propLogic0 _ _ fact390 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic0 _ _ fact373 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic8 _ _ _ fact380 fact382 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : ¬(TopologyByExample.CountablyMetacompactSpace (sp27)) :=
  propLogic164 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact45
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(TopologyByExample.CountablyMetacompactSpace (sp10)) :=
  propLogic120 _ _ _ fact358 fact395
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : ¬(CompactSpace (sp27)) :=
  propLogic164 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact48
    («conditional_rule.wedge-compact» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(CompactSpace (sp10)) :=
  propLogic120 _ _ _ fact358 fact397 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : ¬(ParacompactSpace (sp27)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact67
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : ¬(ParacompactSpace (sp10)) :=
  propLogic84 _ _ _ fact358 fact399 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : T0Space (sp27) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact60 Shared00.fact162
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : T1Space (sp27) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact55 Shared00.fact167
    («conditional_rule.wedge-t1» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : T2Space (sp27) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact40 Shared00.fact176
    («conditional_rule.wedge-t2» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : T25Space (sp27) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact74 Shared00.fact192
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : TopologyByExample.FunctionallyHausdorffSpace (sp27) :=
  propLogic161 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact61 Shared00.fact163
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic165 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic163 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.Balogh.Arcs) :=
  propLogic103 _ _ _ _ _ Shared02.fact60 Shared02.fact54 Shared02.fact66 Shared02.fact45 (fun _ _ _
    _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-countably-metacompact»
    (X := (TopologyByExample.Balogh.Arcs)))

private theorem condition409 : Nontrivial (OnePoint TopologyByExample.LongRay) := by
  have h852 : Nontrivial (OnePoint TopologyByExample.LongRay) := inferInstance
  exact h852

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  have _h853 : Nontrivial (OnePoint TopologyByExample.LongRay) := condition409
  propLogic110 _ _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact41 Shared03.fact351
    fact408 («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.Balogh.Arcs))
    (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic1 _ _ fact410 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact70
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact72
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact71
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact73
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact75
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact69
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(DiscreteTopology (sp27)) :=
  propLogic164 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact59
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact51
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic164 _ _ _ _ _ Shared02.fact63 Shared03.fact337 Shared02.fact52
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(T0Space (sp8)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact508
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(T1Space (sp8)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact511
    («conditional_rule.wedge-t1» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : ¬(T2Space (sp8)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact495
    («conditional_rule.wedge-t2» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(T25Space (sp8)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact496
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  propLogic122 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact497
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : RegularSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact68 Shared02.fact507
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : CompletelyRegularSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact57 Shared02.fact489
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : NormalSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact54 Shared02.fact503
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : CompletelyNormalSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact53 Shared02.fact487
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact50
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : PreconnectedSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact41 Shared02.fact490
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : TopologyByExample.PathPreconnectedSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact43 Shared02.fact494
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic122 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact482
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : LocallyConnectedSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact66 Shared02.fact484
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact485
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact500
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  have _h908 : Nontrivial TopologyByExample.Balogh.Arcs := condition111
  propLogic69 _ _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact41 Shared02.fact490
    Shared02.fact499 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact437 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact70
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact72
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact71
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact73
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact75
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact69
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(DiscreteTopology (sp8)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact59
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact51
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact52
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(TopologyByExample.CountablyMetacompactSpace (sp8)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact45
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(CompactSpace (sp8)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact48
    («conditional_rule.wedge-compact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(ParacompactSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 Shared02.fact498 Shared02.fact67
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

private theorem fact451 : TopologyByExample.HasClosedPoint (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

private theorem fact452 : ¬(T0Space ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology
    Bool ⊤))) :=
  have _h941 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h942 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

private theorem fact453 : ¬(T0Space (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))) :=
  propLogic107 _ _ fact452 («conditional_rule.uniform-cone-t0» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(T0Space (sp4)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact451 fact453 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(T1Space ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology
    Bool ⊤))) :=
  have _h949 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h950 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

private theorem fact456 : ¬(T1Space (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))) :=
  propLogic107 _ _ fact455 («conditional_rule.uniform-cone-t1» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : ¬(T1Space (sp4)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact451 fact456 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))

private theorem fact458 : ¬(T2Space ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology
    Bool ⊤))) :=
  have _h957 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h958 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

private theorem fact459 : ¬(T2Space (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))) :=
  propLogic32 _ _ fact458 («conditional_rule.uniform-cone-t2-reflection» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : ¬(T2Space (sp4)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact451 fact459 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))

private theorem fact461 : ¬(T25Space ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology
    Bool ⊤))) :=
  have _h965 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h966 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

private theorem fact462 : ¬(T25Space (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))) :=
  propLogic107 _ _ fact461 («conditional_rule.uniform-cone-urysohn» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : ¬(T25Space (sp4)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact451 fact462 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  have _h973 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h974 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

private theorem fact465 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))) :=
  propLogic107 _ _ fact464 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic122 _ _ _ _ _ Shared02.fact63 fact451 fact465
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

private theorem fact467 : RegularSpace ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology
    Bool ⊤)) :=
  propLogic5 _ _ _ Shared02.fact129 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : RegularSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  propLogic4 _ _ fact467 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : RegularSpace (sp4) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact68 fact468
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

private theorem fact470 : CompletelyRegularSpace ((TopologyByExample.BernsteinPlane.carrier) ×
    (WithTopology Bool ⊤)) :=
  propLogic5 _ _ _ Shared02.fact112 Shared03.fact681 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

private theorem fact471 : CompletelyRegularSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  propLogic105 _ _ fact470 («conditional_rule.uniform-cone-completely-regular» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : CompletelyRegularSpace (sp4) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact57 fact471
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

private theorem fact473 : NormalSpace ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology
    Bool ⊤)) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ Shared02.fact109 Shared02.fact114 Shared03.fact689
    Shared03.fact704 Shared03.fact825
    («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

private theorem fact474 : TopologyByExample.CountablyParacompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)) :=
  have _h995 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic43 _ _ _ Shared03.fact596 Shared02.fact114
    («conditional_rule.product-indiscrete-countably-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

private theorem fact475 : NormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  propLogic80 _ _ _ fact473 fact474 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : NormalSpace (sp4) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact54 fact475
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

private theorem fact477 : PerfectlyNormalSpace ((TopologyByExample.BernsteinPlane.carrier) ×
    (WithTopology Bool ⊤)) :=
  have _h1003 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic45 _ _ _ Shared03.fact596 Shared02.fact105
    («conditional_rule.product-indiscrete-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

private theorem fact478 : PerfectlyNormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  propLogic14 _ _ fact477 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

private theorem fact479 : CompletelyNormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  propLogic3 _ _ fact478 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology
    Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : CompletelyNormalSpace (sp4) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact53 fact479
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact50
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

private theorem fact482 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : PreconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  propLogic3 _ _ fact482 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : PreconnectedSpace (sp4) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact41 fact483
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact43 fact482
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

private theorem fact486 : TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : TopologyByExample.ArcConnectedSpace (sp4) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact44 fact486
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : LocallyConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ×
    (WithTopology Bool ⊤)) :=
  propLogic5 _ _ _ Shared02.fact123 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

private theorem fact489 : LocallyConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))) :=
  propLogic4 _ _ fact488 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : LocallyConnectedSpace (sp4) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact66 fact489
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

private theorem fact491 : ¬(LocallyPathConnectedSpace ((TopologyByExample.BernsteinPlane.carrier)
    × (WithTopology Bool ⊤))) :=
  have _h1031 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h1032 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic100 _ _ _ Shared02.fact127 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : ¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))) :=
  propLogic32 _ _ fact491 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact451 fact492
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

private theorem fact494 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))) :=
  propLogic0 _ _ fact492 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact451 fact494
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

private theorem condition496 : Nonempty ((TopologyByExample.BernsteinPlane.carrier) ×
    (WithTopology Bool ⊤)) := by
  have h1044 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  let : Nonempty TopologyByExample.BernsteinPlane.carrier := h1044
  have h1045 : Nonempty (WithTopology Bool ⊤) := condition11
  let : Nonempty (WithTopology Bool ⊤) := h1045
  have h1043 : Nonempty ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)) :=
    inferInstance
  exact h1043

private theorem fact497 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))) :=
  have _h1046 : Nonempty ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)) :=
    condition496
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))

private theorem fact498 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))) :=
  propLogic1 _ _ fact497 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  have _h1049 : Nontrivial TopologyByExample.Balogh.Arcs := condition111
  propLogic69 _ _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact41 fact483 fact498
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact499 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact70
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact72
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology
    Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact71
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact73
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact75
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact69
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(DiscreteTopology (sp4)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact59 («conditional_rule.wedge-discrete»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact51
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact52
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(TopologyByExample.CountablyMetacompactSpace (sp4)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact45
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(CompactSpace (sp4)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact48 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(ParacompactSpace (sp4)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact451 Shared02.fact67
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : T0Space (sp26) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact60 Shared03.fact941
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : T1Space (sp26) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact55 Shared00.fact657
    («conditional_rule.wedge-t1» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : T2Space (sp26) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact40 Shared01.fact890
    («conditional_rule.wedge-t2» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : T25Space (sp26) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact74 Shared00.fact666
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : TopologyByExample.FunctionallyHausdorffSpace (sp26) :=
  propLogic161 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact61 Shared00.fact636
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : RegularSpace (sp26) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact68 Shared02.fact506
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : CompletelyRegularSpace (sp26) :=
  propLogic161 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact57 Shared02.fact488
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : NormalSpace (sp26) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact54 Shared03.fact468
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : CompletelyNormalSpace (sp26) :=
  propLogic161 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact53 Shared03.fact429
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact50
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : PreconnectedSpace (sp26) :=
  propLogic161 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact41 Shared03.fact437
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : TopologyByExample.PathPreconnectedSpace (sp26) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact43 Shared03.fact455
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : TopologyByExample.ArcConnectedSpace (sp26) :=
  propLogic161 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact44 Shared03.fact454
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : LocallyConnectedSpace (sp26) :=
  propLogic160 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact66 Shared03.fact417
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(LocallyPathConnectedSpace (sp26)) :=
  propLogic163 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic163 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition529 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := by
  have h1110 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h1110

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  have _h1111 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition529
  propLogic110 _ _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact41 Shared03.fact437
    fact408 («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.Balogh.Arcs))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact530 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact70
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact72
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact71
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact73
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact75
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact69
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(DiscreteTopology (sp26)) :=
  propLogic164 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact59
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact51
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic164 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact52
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(TopologyByExample.CountablyMetacompactSpace (sp26)) :=
  propLogic164 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact45
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(CompactSpace (sp26)) :=
  propLogic164 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact48
    («conditional_rule.wedge-compact» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(ParacompactSpace (sp26)) :=
  propLogic162 _ _ _ _ _ Shared02.fact63 Shared03.fact408 Shared02.fact67
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Balogh.Arcs)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(T0Space (sp36)) :=
  propLogic93 _ _ _ Shared00.fact1017 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact545 : ¬(T1Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : ¬(T1Space (sp36)) :=
  propLogic93 _ _ _ fact545 («conditional_rule.sum-t1» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : ¬(T2Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(T2Space (sp36)) :=
  propLogic93 _ _ _ fact547 («conditional_rule.sum-t2» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(T25Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(T25Space (sp36)) :=
  propLogic93 _ _ _ fact549 («conditional_rule.sum-urysohn» (X := (TopologyByExample.Balogh.Arcs))
    (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic93 _ _ _ fact551 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : RegularSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared03.fact704 Shared02.fact921 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : RegularSpace (sp36) :=
  propLogic137 _ _ _ Shared02.fact68 fact553 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact555 : CompletelyRegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared03.fact681 Shared02.fact922 («conditional_rule.sum-completely-regular»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : CompletelyRegularSpace (sp36) :=
  propLogic137 _ _ _ Shared02.fact57 fact555 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact557 : NormalSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared03.fact696 Shared03.fact469 («conditional_rule.sum-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : NormalSpace (sp36) :=
  propLogic137 _ _ _ Shared02.fact54 fact557 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact559 : CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared03.fact676 Shared03.fact430 («conditional_rule.sum-completely-normal» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : CompletelyNormalSpace (sp36) :=
  propLogic137 _ _ _ Shared02.fact53 fact559 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact50 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem condition562 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := by
  have h1178 : Nonempty (WithTopology Bool ⊤) := condition11
  let : Nonempty (WithTopology Bool ⊤) := h1178
  have h1177 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := inferInstance
  exact h1177

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(PreconnectedSpace (sp36)) :=
  have _h1176 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1179 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition562
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : ¬(TopologyByExample.PathPreconnectedSpace (sp36)) :=
  have _h1182 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1183 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition562
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Balogh.Arcs))
    (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic0 _ _ fact564 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp36)))

private theorem fact566 : LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared03.fact631 Shared03.fact420 («conditional_rule.sum-locally-connected» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : LocallyConnectedSpace (sp36) :=
  propLogic137 _ _ _ Shared02.fact66 fact566 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact568 : LocallyPathConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared03.fact630 Shared03.fact419
    («conditional_rule.sum-locally-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : LocallyPathConnectedSpace (sp36) :=
  propLogic137 _ _ _ Shared02.fact42 fact568 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact570 : ¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic93 _ _ _ fact570 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  propLogic0 _ _ fact563 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic8 _ _ _ fact567 fact564 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  have _h1204 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1205 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition562
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact72 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact71 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact73 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact75 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact69 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(DiscreteTopology (sp36)) :=
  propLogic68 _ _ _ Shared02.fact59 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact51 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact52 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(TopologyByExample.CountablyMetacompactSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact45 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : ¬(CompactSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact48 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(ParacompactSpace (sp36)) :=
  propLogic68 _ _ _ Shared02.fact67 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(T0Space (sp56)) :=
  propLogic47 _ _ Shared02.fact63 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(T1Space (sp56)) :=
  propLogic1 _ _ fact586 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : TopologyByExample.PathPreconnectedSpace (sp56) :=
  propLogic81 _ _ _ Shared02.fact63 Shared02.fact43
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic24 _ _ Shared02.fact63 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(T2Space (sp56)) :=
  propLogic10 _ _ _ fact588 fact589 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(T25Space (sp56)) :=
  propLogic1 _ _ fact590 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic0 _ _ fact591 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : RegularSpace (sp56) :=
  propLogic81 _ _ _ Shared02.fact63 Shared02.fact68
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : CompletelyRegularSpace (sp56) :=
  propLogic61 _ _ _ Shared02.fact63 Shared02.fact57
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : NormalSpace (sp56) :=
  propLogic81 _ _ _ Shared02.fact63 Shared02.fact54
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : CompletelyNormalSpace (sp56) :=
  propLogic61 _ _ _ Shared02.fact63 Shared02.fact53
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic84 _ _ _ Shared02.fact63 Shared02.fact50
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : PreconnectedSpace (sp56) :=
  propLogic61 _ _ _ Shared02.fact63 Shared02.fact41
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : LocallyConnectedSpace (sp56) :=
  propLogic81 _ _ _ Shared02.fact63 Shared02.fact66
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : LocallyPathConnectedSpace (sp56) :=
  propLogic81 _ _ _ Shared02.fact63 Shared02.fact42
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic47 _ _ Shared02.fact63
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic24 _ _ Shared02.fact63 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic1 _ _ fact602 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  propLogic47 _ _ Shared02.fact63 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected»
    (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic47 _ _ Shared02.fact63
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic0 _ _ fact605 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic1 _ _ fact590 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : ¬(ZeroDimensionalSpace (sp56)) :=
  propLogic47 _ _ Shared02.fact63 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  propLogic0 _ _ fact586 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(DiscreteTopology (sp56)) :=
  propLogic0 _ _ fact608 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic0 _ _ fact597 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic0 _ _ fact611 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(TopologyByExample.CountablyMetacompactSpace (sp56)) :=
  propLogic120 _ _ _ Shared02.fact63 Shared02.fact45
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : ¬(CompactSpace (sp56)) :=
  propLogic120 _ _ _ Shared02.fact63 Shared02.fact48
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(ParacompactSpace (sp56)) :=
  propLogic84 _ _ _ Shared02.fact63 Shared02.fact67
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(T0Space (sp55)) :=
  propLogic47 _ _ Shared02.fact63 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(T1Space (sp55)) :=
  propLogic1 _ _ fact616 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : LocallyPathConnectedSpace (sp55) :=
  propLogic81 _ _ _ Shared02.fact63 Shared02.fact42
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic47 _ _ Shared02.fact63
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(T2Space (sp55)) :=
  propLogic10 _ _ _ fact618 fact619 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : ¬(T25Space (sp55)) :=
  propLogic1 _ _ fact620 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  propLogic0 _ _ fact621 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : RegularSpace (sp55) :=
  propLogic81 _ _ _ Shared02.fact63 Shared02.fact68
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : CompletelyRegularSpace (sp55) :=
  propLogic61 _ _ _ Shared02.fact63 Shared02.fact57
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : NormalSpace (sp55) :=
  propLogic81 _ _ _ Shared02.fact63 Shared02.fact54
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : CompletelyNormalSpace (sp55) :=
  propLogic61 _ _ _ Shared02.fact63 Shared02.fact53
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic84 _ _ _ Shared02.fact63 Shared02.fact50
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : PreconnectedSpace (sp55) :=
  propLogic61 _ _ _ Shared02.fact63 Shared02.fact41
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : TopologyByExample.PathPreconnectedSpace (sp55) :=
  propLogic81 _ _ _ Shared02.fact63 Shared02.fact43
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : TopologyByExample.ArcConnectedSpace (sp55) :=
  propLogic61 _ _ _ Shared02.fact63 Shared02.fact44
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : LocallyConnectedSpace (sp55) :=
  propLogic81 _ _ _ Shared02.fact63 Shared02.fact66
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic24 _ _ Shared02.fact63 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact632 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  propLogic47 _ _ Shared02.fact63 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected»
    (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic47 _ _ Shared02.fact63
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic0 _ _ fact635 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic1 _ _ fact620 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic47 _ _ Shared02.fact63 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  propLogic0 _ _ fact616 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : ¬(DiscreteTopology (sp55)) :=
  propLogic0 _ _ fact638 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic0 _ _ fact627 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic0 _ _ fact641 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(TopologyByExample.CountablyMetacompactSpace (sp55)) :=
  propLogic120 _ _ _ Shared02.fact63 Shared02.fact45
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(CompactSpace (sp55)) :=
  propLogic120 _ _ _ Shared02.fact63 Shared02.fact48
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(ParacompactSpace (sp55)) :=
  propLogic84 _ _ _ Shared02.fact63 Shared02.fact67
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(T0Space (sp37)) :=
  propLogic93 _ _ _ Shared02.fact1152 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(T1Space (sp37)) :=
  propLogic93 _ _ _ Shared02.fact1154 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(T2Space (sp37)) :=
  propLogic93 _ _ _ Shared02.fact1156 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(T25Space (sp37)) :=
  propLogic93 _ _ _ Shared02.fact1158 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic93 _ _ _ Shared02.fact1141 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : RegularSpace (sp37) :=
  propLogic137 _ _ _ Shared02.fact68 Shared02.fact1150 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : CompletelyRegularSpace (sp37) :=
  propLogic137 _ _ _ Shared02.fact57 Shared02.fact1137 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : NormalSpace (sp37) :=
  propLogic137 _ _ _ Shared02.fact54 Shared02.fact1148 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : CompletelyNormalSpace (sp37) :=
  propLogic137 _ _ _ Shared02.fact53 Shared02.fact1134 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact50 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem condition656 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h1373 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h1373
  have h1372 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h1373
    exact (inferInstance))
  exact h1372

private theorem condition657 : Nonempty ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)) := by
  have h1374 : Nonempty (WithTopology (ℝ) ⊤) := condition656
  let : Nonempty (WithTopology (ℝ) ⊤) := h1374
  have h1371 : Nonempty ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)) := inferInstance
  exact h1371

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : ¬(PreconnectedSpace (sp37)) :=
  have _h1370 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1375 : Nonempty ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)) := condition657
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  have _h1378 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1379 : Nonempty ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)) := condition657
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Balogh.Arcs))
    (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic0 _ _ fact659 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : LocallyConnectedSpace (sp37) :=
  propLogic137 _ _ _ Shared02.fact66 Shared02.fact1144 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : LocallyPathConnectedSpace (sp37) :=
  propLogic137 _ _ _ Shared02.fact42 Shared02.fact1145
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : TopologyByExample.LocallyArcConnectedSpace (sp37) :=
  propLogic137 _ _ _ Shared02.fact65 Shared02.fact1142
    («conditional_rule.sum-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic0 _ _ fact658 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic8 _ _ _ fact661 fact659 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  have _h1394 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1395 : Nonempty ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)) := condition657
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact72 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact71 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact73 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact75 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact69 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : ¬(DiscreteTopology (sp37)) :=
  propLogic68 _ _ _ Shared02.fact59 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact51 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact52 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(TopologyByExample.CountablyMetacompactSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact45 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(CompactSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact48 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(ParacompactSpace (sp37)) :=
  propLogic68 _ _ _ Shared02.fact67 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : T0Space (sp77) :=
  propLogic5 _ _ _ Shared02.fact60 Shared02.fact261 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : T1Space (sp77) :=
  propLogic5 _ _ _ Shared02.fact55 Shared02.fact274 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : T2Space (sp77) :=
  propLogic5 _ _ _ Shared02.fact40 Shared02.fact273 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : T25Space (sp77) :=
  propLogic5 _ _ _ Shared02.fact74 Shared02.fact279 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : TopologyByExample.FunctionallyHausdorffSpace (sp77) :=
  propLogic5 _ _ _ Shared02.fact61 Shared02.fact262 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : RegularSpace (sp77) :=
  propLogic5 _ _ _ Shared02.fact68 Shared03.fact703 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : CompletelyRegularSpace (sp77) :=
  propLogic5 _ _ _ Shared02.fact57 Shared03.fact679 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : NormalSpace (sp77) :=
  have _h1434 : Nonempty ℕ := condition266
  propLogic45 _ _ _ Shared03.fact669 Shared02.fact54
    («conditional_rule.product-with-discrete-second-factor-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : CompletelyNormalSpace (sp77) :=
  have _h1437 : Nonempty ℕ := condition266
  propLogic43 _ _ _ Shared03.fact669 Shared02.fact53
    («conditional_rule.product-with-discrete-second-factor-completely-normal» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(PerfectlyNormalSpace (sp77)) :=
  have _h1440 : Nonempty ℕ := condition266
  propLogic28 _ _ Shared02.fact50 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(PreconnectedSpace (sp77)) :=
  have _h1443 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1444 : Nonempty ℕ := condition266
  propLogic97 _ _ _ Shared03.fact684 («conditional_rule.product-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(TopologyByExample.PathPreconnectedSpace (sp77)) :=
  have _h1447 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1448 : Nonempty ℕ := condition266
  propLogic97 _ _ _ Shared03.fact701 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(TopologyByExample.ArcConnectedSpace (sp77)) :=
  propLogic0 _ _ fact689 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : LocallyConnectedSpace (sp77) :=
  propLogic5 _ _ _ Shared02.fact66 Shared02.fact265 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : LocallyPathConnectedSpace (sp77) :=
  propLogic5 _ _ _ Shared02.fact42 Shared02.fact266 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : TopologyByExample.LocallyArcConnectedSpace (sp77) :=
  propLogic5 _ _ _ Shared02.fact65 Shared02.fact264 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (ℕ)))

private theorem fact694 : ¬(Subsingleton TopologyByExample.Balogh.Arcs) :=
  propLogic1 _ _ Shared02.fact59 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(TopologyByExample.BiconnectedSpace (sp77)) :=
  propLogic167 _ _ _ fact694 Shared03.fact683
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(TopologyByExample.HasDispersionPoint (sp77)) :=
  propLogic1 _ _ fact695 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(TopologyByExample.StronglyConnectedSpace (sp77)) :=
  have _h1465 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1466 : Nonempty ℕ := condition266
  propLogic100 _ _ _ Shared02.fact70 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp77)) :=
  have _h1469 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1470 : Nonempty ℕ := condition266
  propLogic100 _ _ _ Shared02.fact72 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(TotallyDisconnectedSpace (sp77)) :=
  have _h1473 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1474 : Nonempty ℕ := condition266
  propLogic100 _ _ _ Shared02.fact71 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(TotallySeparatedSpace (sp77)) :=
  have _h1477 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1478 : Nonempty ℕ := condition266
  propLogic100 _ _ _ Shared02.fact73 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(ZeroDimensionalSpace (sp77)) :=
  have _h1481 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1482 : Nonempty ℕ := condition266
  propLogic100 _ _ _ Shared02.fact75 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(TopologyByExample.ScatteredSpace (sp77)) :=
  have _h1485 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1486 : Nonempty ℕ := condition266
  propLogic100 _ _ _ Shared02.fact69 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(DiscreteTopology (sp77)) :=
  have _h1489 : Nonempty ℕ := condition266
  propLogic28 _ _ Shared02.fact59 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(TopologicalSpace.MetrizableSpace (sp77)) :=
  have _h1492 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1493 : Nonempty ℕ := condition266
  propLogic100 _ _ _ Shared02.fact51 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp77)) :=
  have _h1496 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1497 : Nonempty ℕ := condition266
  propLogic100 _ _ _ Shared02.fact52 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(TopologyByExample.CountablyMetacompactSpace (sp77)) :=
  have _h1500 : Nonempty ℕ := condition266
  propLogic28 _ _ Shared02.fact45 («conditional_rule.product-countably-metacompact-first-factor» (X
    := (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(CompactSpace (sp77)) :=
  have _h1503 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1504 : Nonempty ℕ := condition266
  propLogic100 _ _ _ Shared02.fact48 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(ParacompactSpace (sp77)) :=
  have _h1507 : Nonempty ℕ := condition266
  propLogic28 _ _ Shared02.fact67 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(T0Space (sp70)) :=
  have _h1510 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1511 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(T1Space (sp70)) :=
  have _h1514 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1515 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(T2Space (sp70)) :=
  have _h1518 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1519 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(T25Space (sp70)) :=
  have _h1522 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1523 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp70)) :=
  have _h1526 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1527 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : RegularSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact68 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : CompletelyRegularSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact57 Shared03.fact681 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : NormalSpace (sp70) :=
  have _h1534 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic45 _ _ _ Shared03.fact596 Shared02.fact54 («conditional_rule.product-indiscrete-normal»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : CompletelyNormalSpace (sp70) :=
  have _h1537 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic43 _ _ _ Shared03.fact596 Shared02.fact53
    («conditional_rule.product-indiscrete-completely-normal» (X := (TopologyByExample.Balogh.Arcs))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(PerfectlyNormalSpace (sp70)) :=
  have _h1540 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic28 _ _ Shared02.fact50 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : PreconnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact41 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : TopologyByExample.PathPreconnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact43 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : TopologyByExample.ArcConnectedSpace (sp70) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared02.fact44 Shared02.fact72
    («conditional_rule.product-arc-connected-ultraconnected» (X := (TopologyByExample.Balogh.Arcs))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : LocallyConnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact66 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : LocallyPathConnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact42 Shared03.fact630 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : TopologyByExample.LocallyArcConnectedSpace (sp70) :=
  have _h1553 : Nontrivial TopologyByExample.Balogh.Arcs := condition111
  propLogic131 _ _ _ _ Shared02.fact44 Shared02.fact65 Shared03.fact596
    («conditional_rule.product-locally-arc-connected-indiscrete» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic167 _ _ _ fact694 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic1 _ _ fact725 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(TopologyByExample.StronglyConnectedSpace (sp70)) :=
  have _h1560 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1561 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic100 _ _ _ Shared02.fact70 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  have _h1564 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1565 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic100 _ _ _ Shared02.fact72 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(TotallyDisconnectedSpace (sp70)) :=
  have _h1568 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1569 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic100 _ _ _ Shared02.fact71 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(TotallySeparatedSpace (sp70)) :=
  have _h1572 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1573 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic100 _ _ _ Shared02.fact73 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : ¬(ZeroDimensionalSpace (sp70)) :=
  have _h1576 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1577 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic100 _ _ _ Shared02.fact75 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  have _h1580 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1581 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic100 _ _ _ Shared02.fact69 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : ¬(DiscreteTopology (sp70)) :=
  have _h1584 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic28 _ _ Shared02.fact59 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  have _h1587 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1588 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic100 _ _ _ Shared02.fact51 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  have _h1591 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1592 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic100 _ _ _ Shared02.fact52 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : ¬(TopologyByExample.CountablyMetacompactSpace (sp70)) :=
  have _h1595 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic28 _ _ Shared02.fact45 («conditional_rule.product-countably-metacompact-first-factor» (X
    := (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(CompactSpace (sp70)) :=
  have _h1598 : Nonempty TopologyByExample.Balogh.Arcs := condition226
  have _h1599 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic100 _ _ _ Shared02.fact48 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(ParacompactSpace (sp70)) :=
  have _h1602 : Nonempty (WithTopology Bool ⊤) := condition11
  propLogic28 _ _ Shared02.fact67 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.Balogh.Arcs) :=
  propLogic38 _ _ _ Shared02.fact65 Shared02.fact59 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.Balogh.Arcs)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : T0Space (sp39) :=
  propLogic138 _ _ _ Shared02.fact82 Shared02.fact1055 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : T1Space (sp39) :=
  propLogic138 _ _ _ Shared02.fact88 Shared02.fact1038 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : T2Space (sp39) :=
  propLogic138 _ _ _ Shared02.fact87 Shared02.fact1046 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : T25Space (sp39) :=
  propLogic138 _ _ _ Shared02.fact92 Shared02.fact1057 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : TopologyByExample.FunctionallyHausdorffSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact83 Shared02.fact1036
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Balogh.Space)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : RegularSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact86 Shared02.fact1027 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : CompletelyRegularSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact78 Shared02.fact1028 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : NormalSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact84 Shared02.fact1047 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : CompletelyNormalSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact76 Shared02.fact1026 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic100 _ _ _ Shared02.fact85 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition750 : Nonempty TopologyByExample.PseudoArcConstruction.Space := by
  have h1628 : Nonempty TopologyByExample.PseudoArcConstruction.Space := inferInstance
  exact h1628

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(PreconnectedSpace (sp39)) :=
  have _h1627 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h1629 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition750
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Balogh.Space)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  have _h1632 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h1633 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition750
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Balogh.Space))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact752 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(LocallyConnectedSpace (sp39)) :=
  propLogic100 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic100 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic100 _ _ _ fact23 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic0 _ _ fact751 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp39)))

private theorem fact758 : ¬(TopologyByExample.HasCountableDispersionSet (sp39)) :=
  propLogic97 _ _ _ Shared02.fact1041 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact758 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  have _h1650 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h1651 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition750
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : TopologyByExample.TotallyPathDisconnectedSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact90 Shared02.fact1037
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.Balogh.Space)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic97 _ _ _ Shared02.fact1051 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic97 _ _ _ Shared02.fact1056 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic97 _ _ _ Shared02.fact1058 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic97 _ _ _ Shared02.fact1052 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(DiscreteTopology (sp39)) :=
  propLogic100 _ _ _ fact22 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic100 _ _ _ fact35 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic100 _ _ _ fact37 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TopologyByExample.CountablyMetacompactSpace (sp39)) :=
  propLogic100 _ _ _ Shared02.fact79 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(CompactSpace (sp39)) :=
  propLogic100 _ _ _ fact42 («conditional_rule.sum-compact» (X := (TopologyByExample.Balogh.Space))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(ParacompactSpace (sp39)) :=
  propLogic100 _ _ _ fact44 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : T2Space TopologyByExample.Balogh.Bernstein := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : T1Space TopologyByExample.Balogh.Bernstein :=
  propLogic3 _ _ fact772 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.Balogh.Bernstein)))

private theorem condition774 : Nonempty TopologyByExample.Balogh.Bernstein := by
  have h1679 : Nonempty TopologyByExample.Balogh.Bernstein := inferInstance
  exact h1679

private theorem fact775 : TopologyByExample.HasClosedPoint TopologyByExample.Balogh.Bernstein :=
  have _h1680 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  propLogic3 _ _ fact773 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.Balogh.Bernstein)))

private theorem fact776 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))
    :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : T0Space TopologyByExample.Balogh.Bernstein :=
  propLogic3 _ _ fact773 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : T0Space (sp2) :=
  propLogic123 _ _ _ _ _ fact775 fact776 fact777 Shared00.fact1121 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : T1Space (sp2) :=
  propLogic123 _ _ _ _ _ fact775 fact776 fact773 Shared00.fact1122 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : T2Space (sp2) :=
  propLogic123 _ _ _ _ _ fact775 fact776 fact772 Shared00.fact1123 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : CompletelyNormalSpace TopologyByExample.Balogh.Bernstein := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : NormalSpace TopologyByExample.Balogh.Bernstein :=
  propLogic4 _ _ fact781 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : R0Space TopologyByExample.Balogh.Bernstein :=
  propLogic3 _ _ fact773 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : CompletelyRegularSpace TopologyByExample.Balogh.Bernstein :=
  propLogic5 _ _ _ fact782 fact783 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Balogh.Bernstein :=
  propLogic6 _ _ _ fact784 fact777 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : T25Space TopologyByExample.Balogh.Bernstein :=
  propLogic4 _ _ fact785 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : T25Space (sp2) :=
  propLogic123 _ _ _ _ _ fact775 fact776 fact786 Shared00.fact1126
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Balogh.Bernstein)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : TopologyByExample.FunctionallyHausdorffSpace (sp2) :=
  propLogic121 _ _ _ _ _ fact775 fact776 fact785 Shared00.fact1112
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Bernstein)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : RegularSpace TopologyByExample.Balogh.Bernstein :=
  propLogic4 _ _ fact784 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : RegularSpace (sp2) :=
  propLogic123 _ _ _ _ _ fact775 fact776 fact789 Shared00.fact1119
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Bernstein)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : CompletelyRegularSpace (sp2) :=
  propLogic121 _ _ _ _ _ fact775 fact776 fact784 Shared00.fact1108
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Bernstein)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : NormalSpace (sp2) :=
  propLogic123 _ _ _ _ _ fact775 fact776 fact782 Shared00.fact1118 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : CompletelyNormalSpace (sp2) :=
  propLogic121 _ _ _ _ _ fact775 fact776 fact781 Shared00.fact1103
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Bernstein)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Balogh.Bernstein) :=
    TopologyByExample.Balogh.not_countablyMetacompactBernstein

private theorem fact795 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.Balogh.Bernstein) :=
  propLogic1 _ _ fact794 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(PerfectlyNormalSpace TopologyByExample.Balogh.Bernstein) :=
  propLogic1 _ _ fact795 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact796 («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : PreconnectedSpace TopologyByExample.Balogh.Bernstein := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : PreconnectedSpace (sp2) :=
  propLogic121 _ _ _ _ _ fact775 fact776 fact798 Shared00.fact1109
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Bernstein)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.Balogh.Bernstein := inferInstance

private theorem fact801 : ¬(TopologyByExample.FullyT4Space TopologyByExample.Balogh.Bernstein) :=
  propLogic1 _ _ fact795 (fun _ ↦ «conditional_rule.fully-t4-implies-countably-paracompact» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(DiscreteTopology TopologyByExample.Balogh.Bernstein) :=
  propLogic0 _ _ fact801 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X :=
    (TopologyByExample.Balogh.Bernstein)))

private theorem fact803 : ¬(Subsingleton TopologyByExample.Balogh.Bernstein) :=
  propLogic1 _ _ fact802 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Balogh.Bernstein) :=
  propLogic2 _ _ _ fact800 fact803 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(TopologyByExample.PathPreconnectedSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact804 («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.Balogh.Bernstein) :=
  propLogic0 _ _ fact804 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(TopologyByExample.ArcConnectedSpace (sp2)) :=
  propLogic150 _ _ _ _ _ fact775 fact776 fact806 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(LocallyConnectedSpace (sp2)) :=
  propLogic125 _ _ _ _ _ fact775 fact776 Shared00.fact1115
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Balogh.Bernstein)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(LocallyPathConnectedSpace TopologyByExample.Balogh.Bernstein) :=
  propLogic7 _ _ _ fact800 fact802 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact809 («conditional_rule.wedge-locally-path-connected»
    (X := (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.Balogh.Bernstein) :=
  propLogic0 _ _ fact809 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact811 («conditional_rule.wedge-locally-arc-connected» (X
    := (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

private theorem condition813 : Nontrivial TopologyByExample.Balogh.Bernstein := by
  have h1748 : Nontrivial TopologyByExample.Balogh.Bernstein := inferInstance
  exact h1748

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  have _h1749 : Nontrivial TopologyByExample.Balogh.Bernstein := condition813
  propLogic69 _ _ _ _ _ _ fact775 fact776 fact798 Shared00.fact1109 Shared00.fact1113
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.Balogh.Bernstein)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact814 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

private theorem fact816 : ¬(IndiscreteTopology TopologyByExample.Balogh.Bernstein) :=
  propLogic0 _ _ fact796 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.Balogh.Bernstein) :=
  propLogic48 _ _ _ fact784 fact816 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact817 («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : TopologyByExample.TotallyPathDisconnectedSpace (sp2) :=
  propLogic123 _ _ _ _ _ fact775 fact776 fact800 Shared00.fact1124
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Bernstein))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : ¬(TotallyDisconnectedSpace TopologyByExample.Balogh.Bernstein) :=
  propLogic9 _ _ _ fact798 fact802 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact820 («conditional_rule.wedge-totally-disconnected» (X
    := (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : ¬(TotallySeparatedSpace TopologyByExample.Balogh.Bernstein) :=
  propLogic1 _ _ fact820 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact822 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : LocallyConnectedSpace TopologyByExample.Balogh.Bernstein := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(ZeroDimensionalSpace TopologyByExample.Balogh.Bernstein) :=
  propLogic9 _ _ _ fact824 fact796 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact825 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.Balogh.Bernstein) :=
  propLogic8 _ _ _ fact773 fact820 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact827 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(DiscreteTopology (sp2)) :=
  propLogic150 _ _ _ _ _ fact775 fact776 fact802 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.Balogh.Bernstein) :=
  propLogic0 _ _ fact796 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact830 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Balogh.Bernstein) :=
  propLogic0 _ _ fact830 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic150 _ _ _ _ _ fact775 fact776 fact832 («conditional_rule.wedge-completely-metrizable» (X
    := (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(TopologyByExample.CountablyMetacompactSpace (sp2)) :=
  propLogic150 _ _ _ _ _ fact775 fact776 fact794 («conditional_rule.wedge-countably-metacompact» (X
    := (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(TopologyByExample.MetacompactSpace TopologyByExample.Balogh.Bernstein)
    :=
  propLogic1 _ _ fact794 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(SigmaCompactSpace TopologyByExample.Balogh.Bernstein) :=
  propLogic39 _ _ _ fact772 fact835 (fun _ _ ↦
    «conditional_rule.sigma-compact-t2-implies-metacompact» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(CompactSpace TopologyByExample.Balogh.Bernstein) :=
  propLogic0 _ _ fact836 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : ¬(CompactSpace (sp2)) :=
  propLogic150 _ _ _ _ _ fact775 fact776 fact837 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(ParacompactSpace TopologyByExample.Balogh.Bernstein) :=
  propLogic1 _ _ fact795 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(ParacompactSpace (sp2)) :=
  propLogic124 _ _ _ _ _ fact775 fact776 fact839 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : T0Space (sp73) :=
  propLogic5 _ _ _ fact777 Shared02.fact261 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : T1Space (sp73) :=
  propLogic5 _ _ _ fact773 Shared02.fact274 (fun _ _ ↦ «conditional_rule.product-t1.forward» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : T2Space (sp73) :=
  propLogic5 _ _ _ fact772 Shared02.fact273 (fun _ _ ↦ «conditional_rule.product-t2.forward» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : T25Space (sp73) :=
  propLogic5 _ _ _ fact786 Shared02.fact279 (fun _ _ ↦ «conditional_rule.product-urysohn.forward»
    (X := (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : TopologyByExample.FunctionallyHausdorffSpace (sp73) :=
  propLogic5 _ _ _ fact785 Shared02.fact262 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : RegularSpace (sp73) :=
  propLogic5 _ _ _ fact789 Shared03.fact703 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : CompletelyRegularSpace (sp73) :=
  propLogic5 _ _ _ fact784 Shared03.fact679 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : NormalSpace (sp73) :=
  have _h1816 : Nonempty ℕ := condition266
  propLogic45 _ _ _ Shared03.fact669 fact782
    («conditional_rule.product-with-discrete-second-factor-normal» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : CompletelyNormalSpace (sp73) :=
  have _h1819 : Nonempty ℕ := condition266
  propLogic43 _ _ _ Shared03.fact669 fact781
    («conditional_rule.product-with-discrete-second-factor-completely-normal» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(PerfectlyNormalSpace (sp73)) :=
  have _h1822 : Nonempty ℕ := condition266
  propLogic28 _ _ fact796 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(PreconnectedSpace (sp73)) :=
  have _h1825 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1826 : Nonempty ℕ := condition266
  propLogic97 _ _ _ Shared03.fact684 («conditional_rule.product-connected» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  have _h1829 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1830 : Nonempty ℕ := condition266
  propLogic100 _ _ _ fact804 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact852 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : LocallyConnectedSpace (sp73) :=
  propLogic5 _ _ _ fact824 Shared02.fact265 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(LocallyPathConnectedSpace (sp73)) :=
  have _h1837 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1838 : Nonempty ℕ := condition266
  propLogic100 _ _ _ fact809 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact855 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic167 _ _ _ fact803 Shared03.fact683
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic1 _ _ fact857 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  have _h1847 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1848 : Nonempty ℕ := condition266
  propLogic100 _ _ _ fact817 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : TopologyByExample.TotallyPathDisconnectedSpace (sp73) :=
  propLogic5 _ _ _ fact800 Shared02.fact277 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(TotallyDisconnectedSpace (sp73)) :=
  have _h1853 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1854 : Nonempty ℕ := condition266
  propLogic100 _ _ _ fact820 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(TotallySeparatedSpace (sp73)) :=
  have _h1857 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1858 : Nonempty ℕ := condition266
  propLogic100 _ _ _ fact822 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(ZeroDimensionalSpace (sp73)) :=
  have _h1861 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1862 : Nonempty ℕ := condition266
  propLogic100 _ _ _ fact825 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(TopologyByExample.ScatteredSpace (sp73)) :=
  have _h1865 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1866 : Nonempty ℕ := condition266
  propLogic100 _ _ _ fact827 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : ¬(DiscreteTopology (sp73)) :=
  have _h1869 : Nonempty ℕ := condition266
  propLogic28 _ _ fact802 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  have _h1872 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1873 : Nonempty ℕ := condition266
  propLogic100 _ _ _ fact830 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  have _h1876 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1877 : Nonempty ℕ := condition266
  propLogic100 _ _ _ fact832 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(TopologyByExample.CountablyMetacompactSpace (sp73)) :=
  have _h1880 : Nonempty ℕ := condition266
  propLogic28 _ _ fact794 («conditional_rule.product-countably-metacompact-first-factor» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(CompactSpace (sp73)) :=
  have _h1883 : Nonempty TopologyByExample.Balogh.Bernstein := condition774
  have _h1884 : Nonempty ℕ := condition266
  propLogic100 _ _ _ fact837 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(ParacompactSpace (sp73)) :=
  have _h1887 : Nonempty ℕ := condition266
  propLogic28 _ _ fact839 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Balogh.Bernstein)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.Balogh.Bernstein)
    :=
  propLogic8 _ _ _ fact824 fact817 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.Balogh.Bernstein) :=
  propLogic103 _ _ _ _ _ fact777 fact782 fact824 fact794 (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-countably-metacompact»
    (X := (TopologyByExample.Balogh.Bernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : T0Space (sp51) :=
  propLogic137 _ _ _ Shared03.fact144 Shared02.fact82 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : T1Space (sp51) :=
  propLogic137 _ _ _ Shared03.fact133 Shared02.fact88 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : T2Space (sp51) :=
  propLogic137 _ _ _ Shared03.fact130 Shared02.fact87 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : T25Space (sp51) :=
  propLogic137 _ _ _ Shared03.fact147 Shared02.fact92 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : TopologyByExample.FunctionallyHausdorffSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact140 Shared02.fact83
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.ErdosNormExtension)) (Y
    := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : RegularSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact141 Shared02.fact86 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : CompletelyRegularSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact135 Shared02.fact78 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : NormalSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact131 Shared02.fact84 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : CompletelyNormalSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact128 Shared02.fact76 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(PerfectlyNormalSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact85 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition883 : Nonempty TopologyByExample.ErdosNormExtension := by
  have h1914 : Nonempty TopologyByExample.ErdosNormExtension := inferInstance
  exact h1914

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : ¬(PreconnectedSpace (sp51)) :=
  have _h1915 : Nonempty TopologyByExample.ErdosNormExtension := condition883
  have _h1916 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : ¬(TopologyByExample.PathPreconnectedSpace (sp51)) :=
  have _h1919 : Nonempty TopologyByExample.ErdosNormExtension := condition883
  have _h1920 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  propLogic0 _ _ fact885 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : ¬(LocallyConnectedSpace (sp51)) :=
  propLogic93 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : ¬(LocallyPathConnectedSpace (sp51)) :=
  propLogic93 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic93 _ _ _ fact23 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic0 _ _ fact884 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact890 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  have _h1935 : Nonempty TopologyByExample.ErdosNormExtension := condition883
  have _h1936 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : TopologyByExample.TotallyPathDisconnectedSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact145 Shared02.fact90
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : TotallyDisconnectedSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact132 Shared02.fact89 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic68 _ _ _ Shared03.fact146 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : ¬(ZeroDimensionalSpace (sp51)) :=
  propLogic68 _ _ _ Shared03.fact148 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic68 _ _ _ Shared03.fact143 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : ¬(DiscreteTopology (sp51)) :=
  propLogic93 _ _ _ fact22 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic93 _ _ _ fact35 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic93 _ _ _ fact37 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(TopologyByExample.CountablyMetacompactSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact79 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(CompactSpace (sp51)) :=
  propLogic93 _ _ _ fact42 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : ¬(ParacompactSpace (sp51)) :=
  propLogic93 _ _ _ fact44 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : T0Space (sp58) :=
  propLogic137 _ _ _ Shared02.fact239 Shared02.fact82 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : T1Space (sp58) :=
  propLogic137 _ _ _ Shared02.fact219 Shared02.fact88 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : T2Space (sp58) :=
  propLogic137 _ _ _ Shared02.fact217 Shared02.fact87 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : T25Space (sp58) :=
  propLogic137 _ _ _ Shared02.fact241 Shared02.fact92 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : TopologyByExample.FunctionallyHausdorffSpace (sp58) :=
  propLogic137 _ _ _ Shared02.fact228 Shared02.fact83
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : RegularSpace (sp58) :=
  propLogic137 _ _ _ Shared02.fact234 Shared02.fact86 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : CompletelyRegularSpace (sp58) :=
  propLogic137 _ _ _ Shared02.fact221 Shared02.fact78 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : NormalSpace (sp58) :=
  propLogic137 _ _ _ Shared02.fact218 Shared02.fact84 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : CompletelyNormalSpace (sp58) :=
  propLogic137 _ _ _ Shared02.fact214 Shared02.fact76 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : ¬(PerfectlyNormalSpace (sp58)) :=
  propLogic93 _ _ _ Shared02.fact85 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition914 : Nonempty TopologyByExample.CompleteErdos := by
  have h1981 : Nonempty TopologyByExample.CompleteErdos := inferInstance
  exact h1981

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(PreconnectedSpace (sp58)) :=
  have _h1982 : Nonempty TopologyByExample.CompleteErdos := condition914
  have _h1983 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(TopologyByExample.PathPreconnectedSpace (sp58)) :=
  have _h1986 : Nonempty TopologyByExample.CompleteErdos := condition914
  have _h1987 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.CompleteErdos))
    (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact916 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : ¬(LocallyConnectedSpace (sp58)) :=
  propLogic93 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(LocallyPathConnectedSpace (sp58)) :=
  propLogic93 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic93 _ _ _ fact23 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic0 _ _ fact915 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic1 _ _ fact921 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  have _h2002 : Nonempty TopologyByExample.CompleteErdos := condition914
  have _h2003 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : TopologyByExample.TotallyPathDisconnectedSpace (sp58) :=
  propLogic137 _ _ _ Shared02.fact240 Shared02.fact90
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : TotallyDisconnectedSpace (sp58) :=
  propLogic137 _ _ _ Shared02.fact222 Shared02.fact89 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : TotallySeparatedSpace (sp58) :=
  propLogic137 _ _ _ Shared02.fact216 Shared02.fact91 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : ¬(ZeroDimensionalSpace (sp58)) :=
  propLogic68 _ _ _ Shared02.fact223 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic68 _ _ _ Shared02.fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : ¬(DiscreteTopology (sp58)) :=
  propLogic93 _ _ _ fact22 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  propLogic93 _ _ _ fact35 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  propLogic93 _ _ _ fact37 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(TopologyByExample.CountablyMetacompactSpace (sp58)) :=
  propLogic93 _ _ _ Shared02.fact79 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(CompactSpace (sp58)) :=
  propLogic93 _ _ _ fact42 («conditional_rule.sum-compact» (X := (TopologyByExample.CompleteErdos))
    (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(ParacompactSpace (sp58)) :=
  propLogic93 _ _ _ fact44 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(T0Space (sp65)) :=
  propLogic97 _ _ _ Shared03.fact710 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(T1Space (sp65)) :=
  propLogic97 _ _ _ Shared03.fact711 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(T2Space (sp65)) :=
  propLogic97 _ _ _ Shared03.fact712 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : ¬(T25Space (sp65)) :=
  propLogic97 _ _ _ Shared03.fact716 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  propLogic97 _ _ _ Shared03.fact692 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : RegularSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact86 Shared03.fact705 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : CompletelyRegularSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact78 Shared03.fact682 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : NormalSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact84 Shared03.fact697 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : CompletelyNormalSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact76 Shared03.fact677 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic100 _ _ _ Shared02.fact85 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

private theorem condition945 : Nonempty (ℕ × WithTopology Bool ⊤) := by
  have h2050 : Nonempty ℕ := condition266
  let : Nonempty ℕ := h2050
  have h2051 : Nonempty (WithTopology Bool ⊤) := condition11
  let : Nonempty (WithTopology Bool ⊤) := h2051
  have h2049 : Nonempty (ℕ × WithTopology Bool ⊤) := inferInstance
  exact h2049

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(PreconnectedSpace (sp65)) :=
  have _h2048 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h2052 : Nonempty (ℕ × WithTopology Bool ⊤) := condition945
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Balogh.Space)) (Y :=
    (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  have _h2055 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h2056 : Nonempty (ℕ × WithTopology Bool ⊤) := condition945
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Balogh.Space))
    (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact947 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(LocallyConnectedSpace (sp65)) :=
  propLogic100 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : ¬(LocallyPathConnectedSpace (sp65)) :=
  propLogic100 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic100 _ _ _ fact23 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic0 _ _ fact946 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact952 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h2071 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h2072 : Nonempty (ℕ × WithTopology Bool ⊤) := condition945
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  propLogic97 _ _ _ Shared03.fact714 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ¬(TotallyDisconnectedSpace (sp65)) :=
  propLogic97 _ _ _ Shared03.fact713 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ¬(TotallySeparatedSpace (sp65)) :=
  propLogic97 _ _ _ Shared03.fact715 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ZeroDimensionalSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact77 Shared03.fact717 («conditional_rule.sum-zero-dimensional» (X
    := (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic97 _ _ _ Shared03.fact706 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(DiscreteTopology (sp65)) :=
  propLogic100 _ _ _ fact22 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic100 _ _ _ fact35 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic100 _ _ _ fact37 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : ¬(TopologyByExample.CountablyMetacompactSpace (sp65)) :=
  propLogic100 _ _ _ Shared02.fact79 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(CompactSpace (sp65)) :=
  propLogic100 _ _ _ fact42 («conditional_rule.sum-compact» (X := (TopologyByExample.Balogh.Space))
    (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(ParacompactSpace (sp65)) :=
  propLogic100 _ _ _ fact44 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : T0Space (sp74) :=
  propLogic138 _ _ _ Shared02.fact82 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : T1Space (sp74) :=
  propLogic138 _ _ _ Shared02.fact88 Shared03.fact760 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : T2Space (sp74) :=
  propLogic138 _ _ _ Shared02.fact87 Shared03.fact759 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : T25Space (sp74) :=
  propLogic138 _ _ _ Shared02.fact92 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : TopologyByExample.FunctionallyHausdorffSpace (sp74) :=
  propLogic138 _ _ _ Shared02.fact83 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Balogh.Space)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : RegularSpace (sp74) :=
  propLogic138 _ _ _ Shared02.fact86 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : CompletelyRegularSpace (sp74) :=
  propLogic138 _ _ _ Shared02.fact78 Shared03.fact782 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : NormalSpace (sp74) :=
  propLogic138 _ _ _ Shared02.fact84 Shared03.fact779 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : CompletelyNormalSpace (sp74) :=
  propLogic138 _ _ _ Shared02.fact76 Shared03.fact1052 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : ¬(PerfectlyNormalSpace (sp74)) :=
  propLogic100 _ _ _ Shared02.fact85 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition976 : Nonempty ℚ := by
  have h2118 : Nonempty ℚ := inferInstance
  exact h2118

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : ¬(PreconnectedSpace (sp74)) :=
  have _h2117 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h2119 : Nonempty ℚ := condition976
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Balogh.Space)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(TopologyByExample.PathPreconnectedSpace (sp74)) :=
  have _h2122 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h2123 : Nonempty ℚ := condition976
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Balogh.Space))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(TopologyByExample.ArcConnectedSpace (sp74)) :=
  propLogic0 _ _ fact978 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : ¬(LocallyConnectedSpace (sp74)) :=
  propLogic100 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(LocallyPathConnectedSpace (sp74)) :=
  propLogic100 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp74)) :=
  propLogic100 _ _ _ fact23 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic0 _ _ fact977 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic1 _ _ fact983 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(TopologyByExample.StronglyConnectedSpace (sp74)) :=
  have _h2138 : Nonempty TopologyByExample.Balogh.Space := condition13
  have _h2139 : Nonempty ℚ := condition976
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : TopologyByExample.TotallyPathDisconnectedSpace (sp74) :=
  propLogic138 _ _ _ Shared02.fact90 Shared03.fact1059
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.Balogh.Space)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : TotallyDisconnectedSpace (sp74) :=
  propLogic138 _ _ _ Shared02.fact89 Shared03.fact786 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : TotallySeparatedSpace (sp74) :=
  propLogic138 _ _ _ Shared02.fact91 Shared03.fact785 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ZeroDimensionalSpace (sp74) :=
  propLogic138 _ _ _ Shared02.fact77 Shared03.fact783 («conditional_rule.sum-zero-dimensional» (X
    := (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  propLogic97 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(DiscreteTopology (sp74)) :=
  propLogic100 _ _ _ fact22 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  propLogic100 _ _ _ fact35 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  propLogic100 _ _ _ fact37 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(TopologyByExample.CountablyMetacompactSpace (sp74)) :=
  propLogic100 _ _ _ Shared02.fact79 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(CompactSpace (sp74)) :=
  propLogic100 _ _ _ fact42 («conditional_rule.sum-compact» (X := (TopologyByExample.Balogh.Space))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(ParacompactSpace (sp74)) :=
  propLogic100 _ _ _ fact44 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Balogh.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : T0Space (sp67) :=
  propLogic14 _ _ Shared02.fact37 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : T0Space (sp34) :=
  propLogic138 _ _ _ Shared02.fact37 fact997 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : TopologyByExample.PathPreconnectedSpace (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : PreconnectedSpace (sp67) :=
  propLogic3 _ _ fact999 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : TopologyByExample.HasIsolatedPoint (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-isolated-point» (X :=
    (TopologyByExample.Appert)))

private theorem fact1002 : ¬(Finite (sp67)) :=
  propLogic13 _ _ Shared02.fact27 («conditional_rule.closed-extension-finite» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(Subsingleton (sp67)) :=
  propLogic1 _ _ fact1002 (fun _ ↦ «conditional_rule.subsingleton-implies-finite» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(T1Space (sp67)) :=
  propLogic106 _ _ _ _ fact1000 fact1001 fact1003 (fun _ _ _ ↦
    «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : ¬(T1Space (sp34)) :=
  propLogic97 _ _ _ fact1004 («conditional_rule.sum-t1» (X := (TopologyByExample.Appert)) (Y :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : PreirreducibleSpace (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(T2Space (sp67)) :=
  propLogic9 _ _ _ fact1006 fact1003 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(T2Space (sp34)) :=
  propLogic97 _ _ _ fact1007 («conditional_rule.sum-t2» (X := (TopologyByExample.Appert)) (Y :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(T25Space (sp67)) :=
  propLogic1 _ _ fact1007 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(T25Space (sp34)) :=
  propLogic97 _ _ _ fact1009 («conditional_rule.sum-urysohn» (X := (TopologyByExample.Appert)) (Y
    := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : TopologyByExample.StronglyConnectedSpace (sp67) :=
  propLogic4 _ _ fact1006 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  propLogic12 _ _ _ fact1011 fact1003 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  propLogic97 _ _ _ fact1012 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : LindelofSpace (sp67) :=
  propLogic14 _ _ Shared02.fact29 («conditional_rule.closed-extension-lindelof» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : TopologyByExample.ScatteredSpace (sp67) :=
  propLogic14 _ _ Shared02.fact30 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : TopologyByExample.HasDispersionPoint (sp67) :=
  propLogic64 _ _ Shared02.fact19 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(CompactSpace (sp67)) :=
  propLogic13 _ _ Shared02.fact9 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : ¬(ParacompactSpace (sp67)) :=
  propLogic168 _ _ _ _ fact1015 fact1016 fact1017 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : ¬(RegularSpace (sp67)) :=
  propLogic48 _ _ _ fact1014 fact1018 (fun _ _ ↦
    «conditional_rule.regular-lindelof-implies-paracompact» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : ¬(RegularSpace (sp34)) :=
  propLogic97 _ _ _ fact1019 («conditional_rule.sum-regular» (X := (TopologyByExample.Appert)) (Y
    := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(SecondCountableTopology TopologyByExample.Appert) :=
  propLogic1 _ _ Shared02.fact12 (fun _ ↦
    «conditional_rule.second-countable-implies-first-countable» (X := (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : ¬(SecondCountableTopology (sp67)) :=
  propLogic13 _ _ fact1021 («conditional_rule.closed-extension-second-countable» (X :=
    (TopologyByExample.Appert)))

private theorem fact1023 : ¬(IndiscreteTopology (sp67)) :=
  propLogic0 _ _ fact1022 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(CompletelyRegularSpace (sp67)) :=
  propLogic2 _ _ _ fact1011 fact1023 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic97 _ _ _ fact1024 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : ¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.Appert) :=
  propLogic1 _ _ Shared02.fact22 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.Appert) :=
  propLogic1 _ _ fact1026 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(TopologyByExample.UltraconnectedSpace (sp67)) :=
  propLogic13 _ _ fact1027 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(NormalSpace (sp67)) :=
  propLogic8 _ _ _ fact1011 fact1028 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(NormalSpace (sp34)) :=
  propLogic97 _ _ _ fact1029 («conditional_rule.sum-normal» (X := (TopologyByExample.Appert)) (Y :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(PreirreducibleSpace TopologyByExample.Appert) :=
  propLogic1 _ _ Shared02.fact3 (fun _ ↦
    «conditional_rule.hyperconnected-implies-extremally-disconnected» (X :=
    (TopologyByExample.Appert)))

private theorem fact1032 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.Appert) :=
  propLogic0 _ _ fact1031 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (TopologyByExample.Appert)))

private theorem fact1033 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp67)) :=
  propLogic13 _ _ fact1032 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(CompletelyNormalSpace (sp67)) :=
  propLogic2 _ _ _ fact1006 fact1033 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : ¬(CompletelyNormalSpace (sp34)) :=
  propLogic97 _ _ _ fact1034 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(PerfectlyNormalSpace (sp67)) :=
  propLogic1 _ _ fact1034 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic97 _ _ _ fact1036 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : Countable (sp67) :=
  propLogic14 _ _ Shared02.fact17 («conditional_rule.closed-extension-countable» (X :=
    (TopologyByExample.Appert)))

private theorem fact1039 : Countable (sp34) :=
  propLogic138 _ _ _ Shared02.fact17 fact1038 («conditional_rule.sum-countable» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  propLogic169 _ _ _ Shared02.fact36 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(PreconnectedSpace (sp34)) :=
  propLogic8 _ _ _ fact1039 fact1040 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : TopologyByExample.ScatteredSpace (sp34) :=
  propLogic138 _ _ _ Shared02.fact30 fact1015 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  propLogic8 _ _ _ fact1042 fact1040 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic0 _ _ fact1043 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(LocallyConnectedSpace (sp34)) :=
  propLogic100 _ _ _ Shared02.fact32 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(LocallyPathConnectedSpace (sp34)) :=
  propLogic100 _ _ _ Shared02.fact33 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic100 _ _ _ Shared02.fact31 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic8 _ _ _ fact1042 fact1040 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic1 _ _ fact1048 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : LocallyPathConnectedSpace (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(WeaklyLocallyCompactSpace (sp67)) :=
  propLogic13 _ _ Shared02.fact8 («conditional_rule.closed-extension-weakly-locally-compact» (X :=
    (TopologyByExample.Appert)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard00
