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
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HausdorffNormalCompactParacompactSpaces
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KnasterDeletedCorkscrewBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterDeletedPlankBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.KnasterNonUrysohnBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterOmegaOneDispersionSpaces
public import LeanPool.TopologyByExample.Spaces.KnasterRudinBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterTychonoffPlankBouquet
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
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
public import LeanPool.TopologyByExample.Theorems.IndiscreteCardinality
import LeanPool.TopologyByExample.Theorems.IntervalGaps
public import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
import LeanPool.TopologyByExample.Theorems.LinkedFilterRecursion
import LeanPool.TopologyByExample.Theorems.LowerSetTopology
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.MultipleOriginArcs
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.OrdinalRayArcs
import LeanPool.TopologyByExample.Theorems.OriginsMetacompact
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
import LeanPool.TopologyByExample.Theorems.TriageBatch2Theorems
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard08

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)) (TopologyByExample.OpenExtension (ℚ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOneTychonoffBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.LineWithOrigins Bool)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LineWithOrigins Bool)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins Bool)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.LineWithOrigins Bool)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := (TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.KnasterKuratowskiFan)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := (TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := (TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := (TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := (TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := (TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := (TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := (TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := (ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp76 := TopologyByExample.LineWithOrigins Bool

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp77 := (Bool) ⊕ (TopologyByExample.LeftRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp78 := TopologyByExample.LineWithOrigins ℕ

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T0Space (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact533 Shared01.fact520
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : ¬(T1Space (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact550
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : ¬(T2Space (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact529
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : ¬(T25Space (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(RegularSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(CompletelyRegularSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(NormalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact528
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(CompletelyNormalSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact10 : PreconnectedSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact524 Shared01.fact518
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact11 : ¬(TopologyByExample.PathPreconnectedSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared01.fact531
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(LocallyConnectedSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared01.fact526
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared01.fact528
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

private theorem condition16 : Nontrivial TopologyByExample.KnasterRudinBouquet := by
  have h34 : Nontrivial TopologyByExample.KnasterRudinBouquet := inferInstance
  exact h34

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  have _h35 : Nontrivial TopologyByExample.KnasterRudinBouquet := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact524 Shared01.fact518
    Shared03.fact540 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic1 _ _ fact17 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared01.fact534
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared01.fact533
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(DiscreteTopology (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologyByExample.CountablyMetacompactSpace (sp30)) :=
  propLogic71 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared01.fact507
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(CompactSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(ParacompactSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared01.fact523 Shared01.fact529
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : T0Space (sp34) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact570 Shared01.fact931
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : T1Space (sp34) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact551 Shared01.fact920
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : T2Space (sp34) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact548 Shared01.fact919
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : T25Space (sp34) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact573 Shared01.fact918
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : TopologyByExample.FunctionallyHausdorffSpace (sp34) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact559 Shared01.fact917
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(RegularSpace (sp34)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared01.fact905
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared01.fact911
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(NormalSpace (sp34)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared01.fact909
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(CompletelyNormalSpace (sp34)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared01.fact910
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared01.fact928
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : PreconnectedSpace (sp34) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact554 Shared01.fact912
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(LocallyConnectedSpace (sp34)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(LocallyPathConnectedSpace (sp34)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared01.fact933
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic12 _ _ _ fact32 fact47 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic12 _ _ _ fact32 fact47 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact571
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact572
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact575
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact568
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(DiscreteTopology (sp34)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared01.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact543
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(TopologyByExample.CountablyMetacompactSpace (sp34)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(CompactSpace (sp34)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared00.fact542
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(ParacompactSpace (sp34)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared01.fact922 Shared01.fact927
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet :=
    TopologyByExample.KnasterDeletedCorkscrewBouquet.functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : T25Space TopologyByExample.KnasterDeletedCorkscrewBouquet :=
  propLogic4 _ _ fact61 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : T2Space TopologyByExample.KnasterDeletedCorkscrewBouquet :=
  propLogic3 _ _ fact62 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : T1Space TopologyByExample.KnasterDeletedCorkscrewBouquet :=
  propLogic3 _ _ fact63 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

private theorem condition65 : Nonempty TopologyByExample.KnasterDeletedCorkscrewBouquet := by
  have h131 : Nonempty TopologyByExample.KnasterDeletedCorkscrewBouquet := inferInstance
  exact h131

private theorem fact66 : TopologyByExample.HasClosedPoint
    TopologyByExample.KnasterDeletedCorkscrewBouquet :=
  have _h132 : Nonempty TopologyByExample.KnasterDeletedCorkscrewBouquet := condition65
  propLogic3 _ _ fact64 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterDeletedCorkscrewBouquet :=
    TopologyByExample.KnasterDeletedCorkscrewBouquet.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : ¬(CompletelyRegularSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
    TopologyByExample.KnasterDeletedCorkscrewBouquet.not_completelyRegularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(ZeroDimensionalSpace TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic1 _ _ fact68 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

private theorem fact70 : ¬(IndiscreteTopology TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic0 _ _ fact69 (fun _ ↦ «conditional_rule.indiscrete-implies-zero-dimensional» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : T0Space TopologyByExample.KnasterDeletedCorkscrewBouquet :=
  propLogic189 _ _ _ fact67 fact70 (fun _ h2 ↦
    «conditional_rule.dispersion-point-not-t0-implies-indiscrete» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : T0Space (sp18) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact369 fact71 Shared01.fact990
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : T1Space (sp18) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact369 fact64 Shared01.fact367
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : T2Space (sp18) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact369 fact63 Shared01.fact366
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : T25Space (sp18) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact369 fact62 Shared01.fact1001
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : TopologyByExample.FunctionallyHausdorffSpace (sp18) :=
  propLogic70 _ _ _ _ _ fact66 Shared01.fact369 fact61 Shared01.fact991
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : RegularSpace TopologyByExample.KnasterDeletedCorkscrewBouquet :=
    TopologyByExample.KnasterDeletedCorkscrewBouquet.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : RegularSpace (sp18) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact369 fact77 Shared01.fact409
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact369 fact68
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

private theorem fact80 : R0Space TopologyByExample.KnasterDeletedCorkscrewBouquet :=
  propLogic3 _ _ fact77 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(NormalSpace TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic39 _ _ _ fact80 fact68 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(NormalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact81 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(CompletelyNormalSpace TopologyByExample.KnasterDeletedCorkscrewBouquet)
    :=
  propLogic0 _ _ fact81 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(CompletelyNormalSpace (sp18)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact369 fact83 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(PerfectlyNormalSpace TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic1 _ _ fact83 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact85 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet :=
  propLogic3 _ _ fact67 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : PreconnectedSpace TopologyByExample.KnasterDeletedCorkscrewBouquet :=
  propLogic4 _ _ fact87 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : PreconnectedSpace (sp18) :=
  propLogic70 _ _ _ _ _ fact66 Shared01.fact369 fact88 Shared01.fact370
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet))
    (Y := (TopologyByExample.RudinArcSpace)))

private theorem fact90 : TopologyByExample.SemiregularSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet :=
  propLogic4 _ _ fact77 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

private theorem fact91 : ¬(ExtremallyDisconnected
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic8 _ _ _ fact90 fact69 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-semiregular-implies-zero-dimensional» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

private theorem fact92 : ¬(PreirreducibleSpace TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic1 _ _ fact91 (fun _ ↦ «conditional_rule.hyperconnected-implies-extremally-disconnected»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic1 _ _ fact81 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic51 _ _ _ _ fact67 fact92 fact93 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-hyperconnected-implies-ultraconnected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(TopologyByExample.PathPreconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact94 («conditional_rule.wedge-path-connected» (X
    := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.RudinArcSpace)))

private theorem fact96 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic27 _ _ _ fact77 fact68 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(DiscreteTopology TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic0 _ _ fact96 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(Subsingleton TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic1 _ _ fact97 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic12 _ _ _ fact87 fact98 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : ¬(TopologyByExample.ArcConnectedSpace (sp18)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact369 fact99 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(LocallyConnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic143 _ _ _ _ fact64 fact87 fact92 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(LocallyConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact101 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic9 _ _ _ fact87 fact97 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : ¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic7 _ _ _ fact63 fact103 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact104
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact103
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

private theorem condition107 : Nontrivial TopologyByExample.KnasterDeletedCorkscrewBouquet := by
  have h208 : Nontrivial TopologyByExample.KnasterDeletedCorkscrewBouquet := inferInstance
  exact h208

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  have _h209 : Nontrivial TopologyByExample.KnasterDeletedCorkscrewBouquet := condition107
  propLogic69 _ _ _ _ _ _ fact66 Shared01.fact369 fact88 Shared01.fact370 Shared01.fact992
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact108 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic66 _ _ _ fact61 fact98 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact110
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic74 _ _ _ _ _ fact66 Shared01.fact369 Shared01.fact999
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic9 _ _ _ fact88 fact97 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact113
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TotallySeparatedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic1 _ _ fact113 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact115 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact69 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic8 _ _ _ fact64 fact113 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact118 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(DiscreteTopology (sp18)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact369 fact97 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(ParacompactSpace TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic39 _ _ _ fact63 fact81 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic0 _ _ fact121 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact122 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic0 _ _ fact122 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact369 fact124
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : ¬(TopologyByExample.CountablyMetacompactSpace (sp18)) :=
  propLogic71 _ _ _ _ _ fact66 Shared01.fact369 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(CompactSpace TopologyByExample.KnasterDeletedCorkscrewBouquet) :=
  propLogic0 _ _ fact96 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(CompactSpace (sp18)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact369 fact127 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : ¬(ParacompactSpace (sp18)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact369 fact121 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : T0Space (sp33) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact538 Shared01.fact520
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(T1Space (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact548
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(T2Space (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact550
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(T25Space (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(RegularSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : NormalSpace (sp33) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact544 Shared01.fact514
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(CompletelyNormalSpace (sp33)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : PreconnectedSpace (sp33) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact530 Shared01.fact518
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared01.fact531
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(LocallyConnectedSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact542
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  have _h286 : Nontrivial TopologyByExample.KnasterRudinBouquet := condition16
  propLogic69 _ _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact530 Shared01.fact518
    Shared02.fact540 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic1 _ _ fact146 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared01.fact534
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact551
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact553
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact555
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact547
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(DiscreteTopology (sp33)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact535
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact543
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared02.fact523
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(TopologyByExample.CountablyMetacompactSpace (sp33)) :=
  propLogic71 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared01.fact507
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(CompactSpace (sp33)) :=
  propLogic71 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared01.fact510
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(ParacompactSpace (sp33)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact523 Shared01.fact529
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(T0Space (sp67)) :=
  propLogic47 _ _ Shared01.fact523 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(T1Space (sp67)) :=
  propLogic1 _ _ fact160 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(T2Space (sp67)) :=
  propLogic1 _ _ fact161 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(T25Space (sp67)) :=
  propLogic1 _ _ fact162 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  propLogic0 _ _ fact163 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : RegularSpace TopologyByExample.KnasterRudinBouquet :=
  propLogic4 _ _ Shared01.fact517 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : RegularSpace (sp67) :=
  propLogic45 _ _ _ Shared01.fact523 fact165 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : CompletelyRegularSpace (sp67) :=
  propLogic43 _ _ _ Shared01.fact523 Shared01.fact517
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : NormalSpace (sp67) :=
  propLogic45 _ _ _ Shared01.fact523 Shared01.fact514
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : ¬(CompletelyNormalSpace (sp67)) :=
  propLogic44 _ _ _ Shared01.fact523 Shared01.fact501
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(PerfectlyNormalSpace (sp67)) :=
  propLogic46 _ _ _ Shared01.fact523 Shared01.fact511
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : PreconnectedSpace (sp67) :=
  propLogic43 _ _ _ Shared01.fact523 Shared01.fact518
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  propLogic46 _ _ _ Shared01.fact523 Shared01.fact531
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic44 _ _ _ Shared01.fact523 Shared01.fact505
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(LocallyConnectedSpace (sp67)) :=
  propLogic46 _ _ _ Shared01.fact523 Shared01.fact526
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(LocallyPathConnectedSpace (sp67)) :=
  propLogic46 _ _ _ Shared01.fact523 Shared01.fact528
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic47 _ _ Shared01.fact523
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic24 _ _ Shared01.fact523 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic1 _ _ fact177 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(TopologyByExample.StronglyConnectedSpace (sp67)) :=
  propLogic47 _ _ Shared01.fact523
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  propLogic47 _ _ Shared01.fact523
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(TotallyDisconnectedSpace (sp67)) :=
  propLogic0 _ _ fact180 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(TotallySeparatedSpace (sp67)) :=
  propLogic1 _ _ fact181 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(ZeroDimensionalSpace (sp67)) :=
  propLogic47 _ _ Shared01.fact523 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  propLogic0 _ _ fact160 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp67)))

private theorem fact185 : ¬(WeaklyLocallyCompactSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic236 _ _ _ _ Shared01.fact506 Shared01.fact500 Shared01.fact504 (fun _ _ _ ↦
    «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

private theorem fact186 : ¬(WeaklyLocallyCompactSpace (sp67)) :=
  propLogic46 _ _ _ Shared01.fact523 fact185
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(DiscreteTopology (sp67)) :=
  propLogic0 _ _ fact186 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  propLogic0 _ _ fact170 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  propLogic0 _ _ fact188 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : ¬(TopologyByExample.CountablyMetacompactSpace (sp67)) :=
  propLogic44 _ _ _ Shared01.fact523 Shared01.fact507
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(CompactSpace (sp67)) :=
  propLogic44 _ _ _ Shared01.fact523 Shared01.fact510
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(ParacompactSpace (sp67)) :=
  propLogic46 _ _ _ Shared01.fact523 Shared01.fact529
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : T0Space (sp51) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1119 Shared01.fact520
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : T1Space (sp51) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1105 Shared01.fact515
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : T2Space (sp51) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1104 Shared01.fact506
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : T25Space (sp51) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1123 Shared01.fact536
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : TopologyByExample.FunctionallyHausdorffSpace (sp51) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1103 Shared01.fact521
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : RegularSpace (sp51) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1091 fact165
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : CompletelyRegularSpace (sp51) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1092 Shared01.fact517
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : NormalSpace (sp51) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1111 Shared01.fact514
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(CompletelyNormalSpace (sp51)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact501
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(PerfectlyNormalSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact511
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : PreconnectedSpace (sp51) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1094 Shared01.fact518
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(TopologyByExample.PathPreconnectedSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact531
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact505
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(LocallyConnectedSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact526
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(LocallyPathConnectedSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact528
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact525
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  have _h413 : Nontrivial TopologyByExample.KnasterRudinBouquet := condition16
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1094 Shared01.fact518
    Shared01.fact1108 («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact209 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact534
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(TotallyDisconnectedSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact532
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact535
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(ZeroDimensionalSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact537
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact533
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : ¬(DiscreteTopology (sp51)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact503
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact512
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact513
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : ¬(TopologyByExample.CountablyMetacompactSpace (sp51)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact507
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(CompactSpace (sp51)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact510
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(ParacompactSpace (sp51)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared01.fact523 Shared01.fact529
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

private theorem fact223 : TopologyByExample.HasClosedPoint (sp19) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : T2Space TopologyByExample.KnasterNonUrysohnBouquet :=
    TopologyByExample.KnasterNonUrysohnBouquet.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : T1Space TopologyByExample.KnasterNonUrysohnBouquet :=
  propLogic3 _ _ fact224 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition226 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := by
  have h448 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := inferInstance
  exact h448

private theorem fact227 : TopologyByExample.HasClosedPoint
    TopologyByExample.KnasterNonUrysohnBouquet :=
  have _h449 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  propLogic3 _ _ fact225 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : T0Space TopologyByExample.KnasterNonUrysohnBouquet :=
  propLogic3 _ _ fact225 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : T0Space (sp19) :=
  propLogic72 _ _ _ _ _ fact227 Shared01.fact523 fact228 Shared01.fact520
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : T0Space (sp0) :=
  propLogic72 _ _ _ _ _ fact223 Shared00.fact877 fact229 Shared00.fact906
    («conditional_rule.wedge-t0» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(T1Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact907 («conditional_rule.wedge-t1» (X
    := (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : ¬(T2Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact908 («conditional_rule.wedge-t2» (X
    := (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(T25Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact913 («conditional_rule.wedge-urysohn»
    (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact876
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(RegularSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact901 («conditional_rule.wedge-regular»
    (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact873
    («conditional_rule.wedge-completely-regular» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

private theorem fact237 : R0Space TopologyByExample.KnasterNonUrysohnBouquet :=
  propLogic3 _ _ fact225 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : ¬(T25Space TopologyByExample.KnasterNonUrysohnBouquet) :=
    TopologyByExample.KnasterNonUrysohnBouquet.not_t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic0 _ _ fact238 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(CompletelyRegularSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic38 _ _ _ fact228 fact239 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(NormalSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic39 _ _ _ fact237 fact240 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(NormalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact241 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(NormalSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact223 Shared00.fact877 fact242 («conditional_rule.wedge-normal» (X :=
    (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact244 : ¬(CompletelyNormalSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic0 _ _ fact241 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact227 Shared01.fact523 fact244
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterNonUrysohnBouquet))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact223 Shared00.fact877 fact245
    («conditional_rule.wedge-completely-normal» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact900
    («conditional_rule.wedge-perfectly-normal» (X := (sp19)) (Y := (TopologyByExample.OpenExtension
    (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterNonUrysohnBouquet :=
    TopologyByExample.KnasterNonUrysohnBouquet.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet :=
  propLogic3 _ _ fact248 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : PreconnectedSpace TopologyByExample.KnasterNonUrysohnBouquet :=
  propLogic4 _ _ fact249 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : PreconnectedSpace (sp19) :=
  propLogic70 _ _ _ _ _ fact227 Shared01.fact523 fact250 Shared01.fact518
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : PreconnectedSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact223 Shared00.fact877 fact251 Shared00.fact874
    («conditional_rule.wedge-connected» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet) :=
    TopologyByExample.KnasterNonUrysohnBouquet.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic11 _ _ _ fact249 fact253 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(TopologyByExample.PathPreconnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact254 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(TopologyByExample.PathPreconnectedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact223 Shared00.fact877 fact255 («conditional_rule.wedge-path-connected»
    (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(TopologyByExample.ArcConnectedSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact868
    («conditional_rule.wedge-arc-connected» (X := (sp19)) (Y := (TopologyByExample.OpenExtension
    (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : ¬(LocallyConnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact895
    («conditional_rule.wedge-locally-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact892
    («conditional_rule.wedge-locally-arc-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : T1Space (sp19) :=
  propLogic72 _ _ _ _ _ fact227 Shared01.fact523 fact225 Shared01.fact515
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : TopologyByExample.HasDispersionPoint (sp19) :=
  propLogic210 _ _ _ _ _ _ _ fact227 Shared01.fact523 fact225 Shared01.fact515 fact248
    Shared01.fact499 («conditional_rule.wedge-dispersion-t1-t1» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : TopologyByExample.HasDispersionPoint (sp0) :=
  propLogic210 _ _ _ _ _ _ _ fact223 Shared00.fact877 fact261 Shared00.fact912 fact262
    Shared00.fact887 («conditional_rule.wedge-dispersion-t1-ultra» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : TopologyByExample.BiconnectedSpace (sp0) :=
  propLogic3 _ _ fact263 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact253
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact223 Shared00.fact877 fact265
    («conditional_rule.wedge-strongly-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact910
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact909
    («conditional_rule.wedge-totally-disconnected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact911
    («conditional_rule.wedge-totally-separated» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact914
    («conditional_rule.wedge-zero-dimensional» (X := (sp19)) (Y := (TopologyByExample.OpenExtension
    (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact905
    («conditional_rule.wedge-scattered» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(DiscreteTopology (sp0)) :=
  propLogic71 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact875
    («conditional_rule.wedge-discrete» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact897
    («conditional_rule.wedge-metrizable» (X := (sp19)) (Y := (TopologyByExample.OpenExtension
    (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact223 Shared00.fact877 Shared00.fact869
    («conditional_rule.wedge-completely-metrizable» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(TopologyByExample.CountablyMetacompactSpace (sp19)) :=
  propLogic71 _ _ _ _ _ fact227 Shared01.fact523 Shared01.fact507
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact223 Shared00.fact877 fact275
    («conditional_rule.wedge-countably-metacompact» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : TopologyByExample.PunctiformSpace
    TopologyByExample.KnasterNonUrysohnBouquet :=
  propLogic42 _ _ _ fact224 fact249 (fun _ _ ↦ «conditional_rule.biconnected-t2-implies-punctiform»
    (X := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(LocallyConnectedSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic11 _ _ _ fact248 fact253 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(DiscreteTopology TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic0 _ _ fact278 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(TotallyDisconnectedSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic9 _ _ _ fact250 fact279 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(CompactSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic8 _ _ _ fact277 fact280 (fun _ _ ↦
    «conditional_rule.compact-punctiform-implies-totally-disconnected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : ¬(CompactSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact227 Shared01.fact523 fact281 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : ¬(CompactSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact223 Shared00.fact877 fact282 («conditional_rule.wedge-compact» (X :=
    (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : ¬(ParacompactSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic39 _ _ _ fact224 fact241 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : ¬(ParacompactSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact284 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(ParacompactSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact223 Shared00.fact877 fact285 («conditional_rule.wedge-paracompact» (X
    := (sp19)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : T0Space (sp63) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1003 Shared01.fact520
    («conditional_rule.wedge-t0» (X := (Prop)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(T1Space (sp63)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (Prop)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(T2Space (sp63)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1005
    («conditional_rule.wedge-t2» (X := (Prop)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(T25Space (sp63)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp63)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(RegularSpace (sp63)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (Prop)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : ¬(CompletelyRegularSpace (sp63)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : NormalSpace (sp63) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1021 Shared01.fact514
    («conditional_rule.wedge-normal» (X := (Prop)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(CompletelyNormalSpace (sp63)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact501
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : ¬(PerfectlyNormalSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact511
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : PreconnectedSpace (sp63) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1020 Shared01.fact518
    («conditional_rule.wedge-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(TopologyByExample.PathPreconnectedSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact531
    («conditional_rule.wedge-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact505
    («conditional_rule.wedge-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : ¬(LocallyConnectedSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact526
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(LocallyPathConnectedSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact528
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact302 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact525
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : TopologyByExample.HasDispersionPoint (sp63) :=
  propLogic201 _ _ _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1038 Shared01.fact515
    Shared01.fact1022 Shared01.fact499 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : TopologyByExample.BiconnectedSpace (sp63) :=
  propLogic3 _ _ fact303 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact534
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(TotallyDisconnectedSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact532
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(TotallySeparatedSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact535
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(ZeroDimensionalSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact537
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact533
    («conditional_rule.wedge-scattered» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(DiscreteTopology (sp63)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact503
    («conditional_rule.wedge-discrete» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact512
    («conditional_rule.wedge-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact513
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(TopologyByExample.CountablyMetacompactSpace (sp63)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact507
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(CompactSpace (sp63)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact510
    («conditional_rule.wedge-compact» (X := (Prop)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : ¬(ParacompactSpace (sp63)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared01.fact523 Shared01.fact529
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : T0Space (sp61) :=
  propLogic178 _ _ Shared01.fact520 Shared01.fact520 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : T1Space (sp61) :=
  propLogic178 _ _ Shared01.fact515 Shared01.fact515 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : T2Space (sp61) :=
  propLogic178 _ _ Shared01.fact506 Shared01.fact506 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : T25Space (sp61) :=
  propLogic178 _ _ Shared01.fact536 Shared01.fact536 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : TopologyByExample.FunctionallyHausdorffSpace (sp61) :=
  propLogic178 _ _ Shared01.fact521 Shared01.fact521 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : RegularSpace (sp61) :=
  propLogic178 _ _ fact165 fact165 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : CompletelyRegularSpace (sp61) :=
  propLogic178 _ _ Shared01.fact517 Shared01.fact517 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : NormalSpace (sp61) :=
  propLogic178 _ _ Shared01.fact514 Shared01.fact514 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(CompletelyNormalSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact501 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : ¬(PerfectlyNormalSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact511 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

private theorem condition327 : Nonempty TopologyByExample.KnasterRudinBouquet := by
  have h642 : Nonempty TopologyByExample.KnasterRudinBouquet := inferInstance
  exact h642

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(PreconnectedSpace (sp61)) :=
  have _h643 : Nonempty TopologyByExample.KnasterRudinBouquet := condition327
  have _h644 : Nonempty TopologyByExample.KnasterRudinBouquet := condition327
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  have _h647 : Nonempty TopologyByExample.KnasterRudinBouquet := condition327
  have _h648 : Nonempty TopologyByExample.KnasterRudinBouquet := condition327
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact330 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact329 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : ¬(LocallyConnectedSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact526 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(LocallyPathConnectedSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact528 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact525 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic0 _ _ fact328 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic1 _ _ fact334 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  have _h663 : Nonempty TopologyByExample.KnasterRudinBouquet := condition327
  have _h664 : Nonempty TopologyByExample.KnasterRudinBouquet := condition327
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : TopologyByExample.TotallyPathDisconnectedSpace (sp61) :=
  propLogic178 _ _ Shared01.fact527 Shared01.fact527
    («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(TotallyDisconnectedSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact532 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(TotallySeparatedSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact535 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(ZeroDimensionalSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact537 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact533 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(DiscreteTopology (sp61)) :=
  propLogic179 _ _ Shared01.fact503 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact512 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact513 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(TopologyByExample.CountablyMetacompactSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact507 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(CompactSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact510 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(ParacompactSpace (sp61)) :=
  propLogic179 _ _ Shared01.fact529 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : T0Space (sp22) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact122 Shared01.fact520
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : T1Space (sp22) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact110 Shared01.fact515
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : T2Space (sp22) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact108 Shared01.fact506
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : T25Space (sp22) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact133 Shared01.fact536
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : TopologyByExample.FunctionallyHausdorffSpace (sp22) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact120 Shared01.fact521
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : RegularSpace (sp22) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact129 fact165
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : CompletelyRegularSpace (sp22) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact112 Shared01.fact517
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : NormalSpace (sp22) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact109 Shared01.fact514
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared01.fact501
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared01.fact511
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : PreconnectedSpace (sp22) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact113 Shared01.fact518
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(TopologyByExample.PathPreconnectedSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(TopologyByExample.ArcConnectedSpace (sp22)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(LocallyConnectedSpace (sp22)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared01.fact526
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  have _h721 : Nontrivial TopologyByExample.KnasterRudinBouquet := condition16
  propLogic69 _ _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact113 Shared01.fact518
    Shared02.fact124 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact364 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : TopologyByExample.TotallyPathDisconnectedSpace (sp22) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact93 Shared01.fact527
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(DiscreteTopology (sp22)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared01.fact512
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(TopologyByExample.CountablyMetacompactSpace (sp22)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared01.fact507
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : ¬(CompactSpace (sp22)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(ParacompactSpace (sp22)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared01.fact523 Shared01.fact529
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : T0Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact118 Shared01.fact520
    («conditional_rule.wedge-t0» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : T1Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact106 Shared01.fact515
    («conditional_rule.wedge-t1» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(T2Space (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact94
    («conditional_rule.wedge-t2» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(T25Space (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact121
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact105
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(RegularSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact117
    («conditional_rule.wedge-regular» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact101
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(NormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact93
    («conditional_rule.wedge-normal» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact97
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact116
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : PreconnectedSpace (sp25) :=
  propLogic70 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact102 Shared01.fact518
    («conditional_rule.wedge-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact115
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact89
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(LocallyConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact112
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact114
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact111
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : TopologyByExample.HasDispersionPoint (sp25) :=
  propLogic210 _ _ _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact106 Shared01.fact515
    Shared03.fact84 Shared01.fact499 («conditional_rule.wedge-dispersion-t1-t1» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : TopologyByExample.BiconnectedSpace (sp25) :=
  propLogic3 _ _ fact394 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared01.fact534
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : TopologyByExample.TotallyPathDisconnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact113 Shared01.fact527
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact119
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact120
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact122
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact103
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(DiscreteTopology (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact104
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact95
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact96
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(TopologyByExample.CountablyMetacompactSpace (sp25)) :=
  propLogic71 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared01.fact507
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(CompactSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared03.fact86
    («conditional_rule.wedge-compact» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : ¬(ParacompactSpace (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact108 Shared01.fact523 Shared01.fact529
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : T2Space (sp19) :=
  propLogic72 _ _ _ _ _ fact227 Shared01.fact523 fact224 Shared01.fact506
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(T25Space (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact238 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact227 Shared01.fact523 fact239
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(RegularSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic12 _ _ _ fact228 fact238 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(RegularSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact411 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact227 Shared01.fact523 fact240
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(PerfectlyNormalSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic1 _ _ fact244 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact414 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic0 _ _ fact254 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact227 Shared01.fact523 fact416 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(LocallyConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact278
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterNonUrysohnBouquet))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(LocallyPathConnectedSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic1 _ _ fact278 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact419
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic0 _ _ fact419 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact421
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : TopologyByExample.BiconnectedSpace (sp19) :=
  propLogic3 _ _ fact262 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet :=
  propLogic36 _ _ _ fact225 fact249 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : TopologyByExample.TotallyPathDisconnectedSpace (sp19) :=
  propLogic72 _ _ _ _ _ fact227 Shared01.fact523 fact424 Shared01.fact527
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact280
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(TotallySeparatedSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic0 _ _ fact238 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact427
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterNonUrysohnBouquet))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(ZeroDimensionalSpace TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic48 _ _ _ fact228 fact427 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact429 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic11 _ _ _ fact249 fact253 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact431 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(DiscreteTopology (sp19)) :=
  propLogic114 _ _ _ _ _ fact227 Shared01.fact523 fact279 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic1 _ _ fact239 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic0 _ _ fact434 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact227 Shared01.fact523 fact435 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterNonUrysohnBouquet) :=
  propLogic0 _ _ fact435 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact227 Shared01.fact523 fact437
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : T0Space (sp10) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact523 fact71 Shared01.fact520
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : T1Space (sp10) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact523 fact64 Shared01.fact515
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : T2Space (sp10) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact523 fact63 Shared01.fact506
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : T25Space (sp10) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact523 fact62 Shared01.fact536
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y
    := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : TopologyByExample.FunctionallyHausdorffSpace (sp10) :=
  propLogic70 _ _ _ _ _ fact66 Shared01.fact523 fact61 Shared01.fact521
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : RegularSpace (sp10) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact523 fact77 fact165 («conditional_rule.wedge-regular» (X
    := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(CompletelyRegularSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact523 fact68
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(NormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact81 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact523 fact83 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact85 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : PreconnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ fact66 Shared01.fact523 fact88 Shared01.fact518
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet))
    (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(TopologyByExample.PathPreconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact94 («conditional_rule.wedge-path-connected» (X
    := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact523 fact99 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(LocallyConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact101 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact104
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact103
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : TopologyByExample.HasDispersionPoint (sp10) :=
  propLogic210 _ _ _ _ _ _ _ fact66 Shared01.fact523 fact64 Shared01.fact515 fact67
    Shared01.fact499 («conditional_rule.wedge-dispersion-t1-t1» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : TopologyByExample.BiconnectedSpace (sp10) :=
  propLogic3 _ _ fact455 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact110
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet :=
  propLogic41 _ _ _ fact87 fact63 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : TopologyByExample.TotallyPathDisconnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ fact66 Shared01.fact523 fact458 Shared01.fact527
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact113
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact115 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact69 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact118 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : ¬(DiscreteTopology (sp10)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact523 fact97 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact122 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact523 fact124
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : ¬(TopologyByExample.CountablyMetacompactSpace (sp10)) :=
  propLogic71 _ _ _ _ _ fact66 Shared01.fact523 Shared01.fact507
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : ¬(CompactSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact66 Shared01.fact523 fact127 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : ¬(ParacompactSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact66 Shared01.fact523 fact121 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.KnasterDeletedCorkscrewBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : T2Space TopologyByExample.KnasterDeletedPlankBouquet :=
    TopologyByExample.KnasterDeletedPlankBouquet.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : T1Space TopologyByExample.KnasterDeletedPlankBouquet :=
  propLogic3 _ _ fact470 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition472 : Nonempty TopologyByExample.KnasterDeletedPlankBouquet := by
  have h937 : Nonempty TopologyByExample.KnasterDeletedPlankBouquet := inferInstance
  exact h937

private theorem fact473 : TopologyByExample.HasClosedPoint
    TopologyByExample.KnasterDeletedPlankBouquet :=
  have _h938 : Nonempty TopologyByExample.KnasterDeletedPlankBouquet := condition472
  propLogic3 _ _ fact471 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : T0Space TopologyByExample.KnasterDeletedPlankBouquet :=
  propLogic3 _ _ fact471 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : T0Space (sp17) :=
  propLogic72 _ _ _ _ _ fact473 Shared01.fact523 fact474 Shared01.fact520
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : T1Space (sp17) :=
  propLogic72 _ _ _ _ _ fact473 Shared01.fact523 fact471 Shared01.fact515
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : T2Space (sp17) :=
  propLogic72 _ _ _ _ _ fact473 Shared01.fact523 fact470 Shared01.fact506
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : CompletelyRegularSpace TopologyByExample.KnasterDeletedPlankBouquet :=
    TopologyByExample.KnasterDeletedPlankBouquet.completelyRegularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : RegularSpace TopologyByExample.KnasterDeletedPlankBouquet :=
  propLogic4 _ _ fact478 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : T25Space TopologyByExample.KnasterDeletedPlankBouquet :=
  propLogic36 _ _ _ fact474 fact479 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : T25Space (sp17) :=
  propLogic72 _ _ _ _ _ fact473 Shared01.fact523 fact480 Shared01.fact536
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterDeletedPlankBouquet :=
  propLogic6 _ _ _ fact478 fact474 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : TopologyByExample.FunctionallyHausdorffSpace (sp17) :=
  propLogic70 _ _ _ _ _ fact473 Shared01.fact523 fact482 Shared01.fact521
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : RegularSpace (sp17) :=
  propLogic72 _ _ _ _ _ fact473 Shared01.fact523 fact479 fact165 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : CompletelyRegularSpace (sp17) :=
  propLogic70 _ _ _ _ _ fact473 Shared01.fact523 fact478 Shared01.fact517
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(NormalSpace TopologyByExample.KnasterDeletedPlankBouquet) :=
    TopologyByExample.KnasterDeletedPlankBouquet.not_normalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(NormalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact486 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : ¬(CompletelyNormalSpace TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic0 _ _ fact486 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic114 _ _ _ _ _ fact473 Shared01.fact523 fact488
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(PerfectlyNormalSpace TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic1 _ _ fact488 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact490 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterDeletedPlankBouquet :=
    TopologyByExample.KnasterDeletedPlankBouquet.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet :=
  propLogic3 _ _ fact492 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : PreconnectedSpace TopologyByExample.KnasterDeletedPlankBouquet :=
  propLogic4 _ _ fact493 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : PreconnectedSpace (sp17) :=
  propLogic70 _ _ _ _ _ fact473 Shared01.fact523 fact494 Shared01.fact518
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(CompactSpace TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic38 _ _ _ fact470 fact486 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

private theorem fact497 : ¬(IndiscreteTopology TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic1 _ _ fact496 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic48 _ _ _ fact478 fact497 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic11 _ _ _ fact493 fact498 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(TopologyByExample.PathPreconnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact499 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologyByExample.FullyT4Space
    TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic0 _ _ fact486 (fun _ ↦ «conditional_rule.fully-t4-implies-normal» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(DiscreteTopology TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic0 _ _ fact501 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(Subsingleton TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic1 _ _ fact502 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic12 _ _ _ fact493 fact503 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic114 _ _ _ _ _ fact473 Shared01.fact523 fact504 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet :=
  propLogic36 _ _ _ fact471 fact493 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic7 _ _ _ fact506 fact502 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(LocallyConnectedSpace TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic11 _ _ _ fact492 fact507 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(LocallyConnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact508
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact507
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic9 _ _ _ fact493 fact502 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact511
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : TopologyByExample.HasDispersionPoint (sp17) :=
  propLogic210 _ _ _ _ _ _ _ fact473 Shared01.fact523 fact471 Shared01.fact515 fact492
    Shared01.fact499 («conditional_rule.wedge-dispersion-t1-t1» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : TopologyByExample.BiconnectedSpace (sp17) :=
  propLogic3 _ _ fact513 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact498
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : TopologyByExample.TotallyPathDisconnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ fact473 Shared01.fact523 fact506 Shared01.fact527
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(TotallyDisconnectedSpace TopologyByExample.KnasterDeletedPlankBouquet)
    :=
  propLogic9 _ _ _ fact494 fact502 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact517
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : ¬(TotallySeparatedSpace TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic1 _ _ fact517 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact519
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : ¬(ZeroDimensionalSpace TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic9 _ _ _ fact494 fact497 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact521 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic8 _ _ _ fact471 fact517 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact523 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(DiscreteTopology (sp17)) :=
  propLogic114 _ _ _ _ _ fact473 Shared01.fact523 fact502 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(ParacompactSpace TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic39 _ _ _ fact470 fact486 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic0 _ _ fact526 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact527 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic0 _ _ fact527 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic114 _ _ _ _ _ fact473 Shared01.fact523 fact529
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : ¬(TopologyByExample.CountablyMetacompactSpace (sp17)) :=
  propLogic71 _ _ _ _ _ fact473 Shared01.fact523 Shared01.fact507
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : ¬(CompactSpace (sp17)) :=
  propLogic114 _ _ _ _ _ fact473 Shared01.fact523 fact496 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y := (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(ParacompactSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact473 Shared01.fact523 fact526 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterRudinBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : T0Space (sp36) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact182 Shared00.fact570
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : T1Space (sp36) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact173 Shared00.fact551
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : T2Space (sp36) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact152 Shared00.fact548
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : T25Space (sp36) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact151 Shared00.fact573
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : TopologyByExample.FunctionallyHausdorffSpace (sp36) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact150 Shared00.fact559
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(RegularSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact162
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact168
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(NormalSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact166
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact167
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact180
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : PreconnectedSpace (sp36) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact169 Shared00.fact554
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(TopologyByExample.PathPreconnectedSpace (sp36)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : ¬(LocallyConnectedSpace (sp36)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(LocallyPathConnectedSpace (sp36)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact184
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  propLogic12 _ _ _ fact535 fact550 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic12 _ _ _ fact535 fact550 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact156
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact183
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact185
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact186
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact181
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : ¬(DiscreteTopology (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact172
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact163
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact164
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact170 Shared00.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(CompactSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(ParacompactSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared00.fact561 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : ¬(T0Space (sp55)) :=
  propLogic47 _ _ fact473 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(T1Space (sp55)) :=
  propLogic1 _ _ fact564 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : ¬(T2Space (sp55)) :=
  propLogic1 _ _ fact565 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : ¬(T25Space (sp55)) :=
  propLogic1 _ _ fact566 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  propLogic0 _ _ fact567 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : RegularSpace (sp55) :=
  propLogic45 _ _ _ fact473 fact479 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : CompletelyRegularSpace (sp55) :=
  propLogic43 _ _ _ fact473 fact478 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(NormalSpace (sp55)) :=
  propLogic46 _ _ _ fact473 fact486 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(CompletelyNormalSpace (sp55)) :=
  propLogic44 _ _ _ fact473 fact488 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic46 _ _ _ fact473 fact490 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : PreconnectedSpace (sp55) :=
  propLogic43 _ _ _ fact473 fact494 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  propLogic46 _ _ _ fact473 fact499 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic44 _ _ _ fact473 fact504 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(LocallyConnectedSpace (sp55)) :=
  propLogic46 _ _ _ fact473 fact508 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(LocallyPathConnectedSpace (sp55)) :=
  propLogic46 _ _ _ fact473 fact507
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic47 _ _ fact473 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic24 _ _ fact473 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact580 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  propLogic47 _ _ fact473 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic47 _ _ fact473 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic0 _ _ fact583 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic1 _ _ fact584 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic47 _ _ fact473 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  propLogic0 _ _ fact564 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.KnasterDeletedPlankBouquet) :=
  propLogic236 _ _ _ _ fact470 fact493 fact503 (fun _ _ _ ↦
    «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(WeaklyLocallyCompactSpace (sp55)) :=
  propLogic46 _ _ _ fact473 fact588
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(DiscreteTopology (sp55)) :=
  propLogic0 _ _ fact589 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic0 _ _ fact573 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic0 _ _ fact591 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterDeletedPlankBouquet :=
    TopologyByExample.KnasterDeletedPlankBouquet.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic43 _ _ _ fact473 fact593
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(CompactSpace (sp55)) :=
  propLogic44 _ _ _ fact473 fact496 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(ParacompactSpace (sp55)) :=
  propLogic46 _ _ _ fact473 fact526 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : T2Space TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
    TopologyByExample.KnasterOmegaOneTychonoffBouquet.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : T1Space TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  propLogic3 _ _ fact597 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition599 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := by
  have h1181 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
    TopologyByExample.KnasterOmegaOneTychonoffBouquet.nonempty
  exact h1181

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : TopologyByExample.HasClosedPoint
    TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  have _h1182 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  propLogic3 _ _ fact598 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : ¬(T0Space (sp48)) :=
  propLogic47 _ _ fact600 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(T1Space (sp48)) :=
  propLogic1 _ _ fact601 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(T2Space (sp48)) :=
  propLogic1 _ _ fact602 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(T25Space (sp48)) :=
  propLogic1 _ _ fact603 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic0 _ _ fact604 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : NormalSpace TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
    TopologyByExample.KnasterOmegaOneTychonoffBouquet.normalSpace

private theorem fact607 : R0Space TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  propLogic3 _ _ fact598 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : CompletelyRegularSpace TopologyByExample.KnasterOmegaOneTychonoffBouquet
    :=
  propLogic5 _ _ _ fact606 fact607 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : RegularSpace TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  propLogic4 _ _ fact608 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : RegularSpace (sp48) :=
  propLogic45 _ _ _ fact600 fact609 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : CompletelyRegularSpace (sp48) :=
  propLogic43 _ _ _ fact600 fact608 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : NormalSpace (sp48) :=
  propLogic45 _ _ _ fact600 fact606 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(CompletelyNormalSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
    TopologyByExample.KnasterOmegaOneTychonoffBouquet.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic44 _ _ _ fact600 fact613 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(PerfectlyNormalSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic1 _ _ fact613 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic46 _ _ _ fact600 fact615 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
    TopologyByExample.KnasterOmegaOneTychonoffBouquet.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  propLogic3 _ _ fact617 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : PreconnectedSpace TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  propLogic4 _ _ fact618 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : PreconnectedSpace (sp48) :=
  propLogic43 _ _ _ fact600 fact619 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
    TopologyByExample.KnasterOmegaOneTychonoffBouquet.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic11 _ _ _ fact618 fact621 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : ¬(TopologyByExample.PathPreconnectedSpace (sp48)) :=
  propLogic46 _ _ _ fact600 fact622 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic0 _ _ fact622 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(TopologyByExample.ArcConnectedSpace (sp48)) :=
  propLogic44 _ _ _ fact600 fact624 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(LocallyConnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
    TopologyByExample.KnasterOmegaOneTychonoffBouquet.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(LocallyConnectedSpace (sp48)) :=
  propLogic46 _ _ _ fact600 fact626 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : ¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic1 _ _ fact626 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : ¬(LocallyPathConnectedSpace (sp48)) :=
  propLogic46 _ _ _ fact600 fact628
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic47 _ _ fact600 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic24 _ _ fact600 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact631 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  propLogic47 _ _ fact600 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic47 _ _ fact600 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic0 _ _ fact634 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic1 _ _ fact635 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(ZeroDimensionalSpace (sp48)) :=
  propLogic47 _ _ fact600 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  propLogic0 _ _ fact601 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : ¬(DiscreteTopology TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic0 _ _ fact626 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

private theorem fact640 : ¬(Subsingleton TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic1 _ _ fact639 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

private theorem fact641 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic236 _ _ _ _ fact597 fact618 fact640 (fun _ _ _ ↦
    «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

private theorem fact642 : ¬(WeaklyLocallyCompactSpace (sp48)) :=
  propLogic46 _ _ _ fact600 fact641
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact642 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic0 _ _ fact616 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic0 _ _ fact644 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
    TopologyByExample.KnasterOmegaOneTychonoffBouquet.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : TopologyByExample.CountablyMetacompactSpace (sp48) :=
  propLogic43 _ _ _ fact600 fact646
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(ParacompactSpace TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
    TopologyByExample.KnasterOmegaOneTychonoffBouquet.not_paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(CompactSpace TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic0 _ _ fact648 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(CompactSpace (sp48)) :=
  propLogic44 _ _ _ fact600 fact649 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(ParacompactSpace (sp48)) :=
  propLogic46 _ _ _ fact600 fact648 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

private theorem fact652 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : ¬(T0Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact382 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : ¬(T1Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact385 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(T2Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact374 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(T25Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact375
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact376
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : RegularSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact566 Shared00.fact381
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : CompletelyRegularSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact553 Shared00.fact362
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : NormalSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact549 Shared00.fact378
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : CompletelyNormalSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact546 Shared00.fact358
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact354
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : PreconnectedSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact554 Shared00.fact365
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : ¬(TopologyByExample.PathPreconnectedSpace (sp4)) :=
  propLogic149 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(TopologyByExample.ArcConnectedSpace (sp4)) :=
  propLogic111 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(LocallyConnectedSpace (sp4)) :=
  propLogic149 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic149 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact373
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

private theorem fact669 : ¬(∀ S : Set (Set TopologyByExample.LongLine), (∀ s ∈ S, IsOpen s ∧
    s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :=
    TopologyByExample.LongLine.not_countableChainCondition

private theorem fact670 : ¬(TopologicalSpace.SeparableSpace TopologyByExample.LongLine) :=
  propLogic1 _ _ fact669 (fun _ ↦ «conditional_rule.separable-implies-countable-chain-condition» (X
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(SecondCountableTopology TopologyByExample.LongLine) :=
  propLogic0 _ _ fact670 (fun _ ↦ «conditional_rule.second-countable-implies-separable» (X :=
    (TopologyByExample.LongLine)))

private theorem fact672 : ¬(SecondCountableTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))) :=
  propLogic46 _ _ _ Shared03.fact413 fact671
    («conditional_rule.indiscrete-loop-blowup-second-countable» (X :=
    (TopologyByExample.LongLine)))

private theorem fact673 : ¬(SecondCountableTopology (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 fact672
    («conditional_rule.wedge-second-countable» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

private theorem fact674 : ¬(Finite (sp4)) :=
  propLogic0 _ _ fact673 (fun _ ↦ «conditional_rule.finite-implies-second-countable» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  propLogic196 _ _ _ fact653 fact674 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X := (sp4)) (h2 := h2))

private theorem fact676 : ¬(IndiscreteTopology (sp4)) :=
  propLogic0 _ _ fact662 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic196 _ _ _ fact653 fact676 (fun _ h2 ↦
    «conditional_rule.dispersion-point-not-t0-implies-indiscrete» (X := (sp4)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact384
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact386
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact387
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact388
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact369
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact383
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : ¬(DiscreteTopology (sp4)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact370
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact355
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact356
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : TopologyByExample.CountablyMetacompactSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact556 Shared00.fact368
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(CompactSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact353
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(ParacompactSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact652 Shared00.fact380
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : T0Space (sp37) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact570 Shared00.fact133
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : T1Space (sp37) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact551 Shared03.fact411
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : T2Space (sp37) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact548 Shared03.fact410
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : T25Space (sp37) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact573 Shared00.fact682
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : TopologyByExample.FunctionallyHausdorffSpace (sp37) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact559 Shared00.fact673
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : RegularSpace (sp37) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact566 Shared02.fact921
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : CompletelyRegularSpace (sp37) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact553 Shared02.fact922
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : NormalSpace (sp37) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact549 Shared03.fact469
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : CompletelyNormalSpace (sp37) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact546 Shared03.fact430
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : PreconnectedSpace (sp37) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact554 Shared03.fact439
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(LocallyConnectedSpace (sp37)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic12 _ _ _ fact691 fact706 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic12 _ _ _ fact691 fact706 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact571
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact572
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact575
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact568
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(DiscreteTopology (sp37)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact543
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : TopologyByExample.CountablyMetacompactSpace (sp37) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact556 Shared03.fact449
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(CompactSpace (sp37)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared00.fact542
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(ParacompactSpace (sp37)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared03.fact413 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : T0Space (sp50) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1119 Shared02.fact575
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : T1Space (sp50) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1105 Shared02.fact574
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : T2Space (sp50) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1104 Shared02.fact573
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : T25Space (sp50) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1123 Shared02.fact591
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : TopologyByExample.FunctionallyHausdorffSpace (sp50) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1103 Shared02.fact576
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : RegularSpace (sp50) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1091 Shared02.fact587
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : CompletelyRegularSpace (sp50) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1092 Shared02.fact569
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : NormalSpace (sp50) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1111 Shared02.fact567
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : CompletelyNormalSpace (sp50) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1090 Shared02.fact566
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : PerfectlyNormalSpace (sp50) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1096 Shared02.fact565
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : PreconnectedSpace (sp50) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1094 Shared02.fact570
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : ¬(TopologyByExample.PathPreconnectedSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact586
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact562
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : ¬(LocallyConnectedSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact583
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(LocallyPathConnectedSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact582
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact580
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

private theorem condition736 : Nontrivial TopologyByExample.KnasterBingHBouquet := by
  have h1438 : Nontrivial TopologyByExample.KnasterBingHBouquet := inferInstance
  exact h1438

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  have _h1439 : Nontrivial TopologyByExample.KnasterBingHBouquet := condition736
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1094 Shared02.fact570
    Shared01.fact1108 («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic1 _ _ fact737 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact585
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact588
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact590
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : ¬(ZeroDimensionalSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact592
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact589
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : ¬(DiscreteTopology (sp50)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact560
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact559
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact564
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared01.fact1098 Shared02.fact572
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : ¬(CompactSpace (sp50)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact563
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(ParacompactSpace (sp50)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact578 Shared02.fact558
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

private theorem fact751 : TopologyByExample.HasClosedPoint (sp64) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : ¬(T0Space (sp16)) :=
  propLogic47 _ _ fact751 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(T1Space (sp16)) :=
  propLogic1 _ _ fact752 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : TopologyByExample.PathPreconnectedSpace (sp64) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : TopologyByExample.PathPreconnectedSpace (sp16) :=
  propLogic45 _ _ _ fact751 fact754 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic24 _ _ fact751 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(T2Space (sp16)) :=
  propLogic10 _ _ _ fact755 fact756 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : ¬(T25Space (sp16)) :=
  propLogic1 _ _ fact757 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic0 _ _ fact758 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : RegularSpace (sp64) :=
  propLogic4 _ _ fact609 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : RegularSpace (sp16) :=
  propLogic45 _ _ _ fact751 fact760 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : CompletelyRegularSpace (sp64) :=
  propLogic105 _ _ fact608 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : CompletelyRegularSpace (sp16) :=
  propLogic43 _ _ _ fact751 fact762 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  propLogic42 _ _ _ fact606 fact646 (fun _ _ ↦
    «conditional_rule.normal-countably-metacompact-implies-countably-paracompact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : NormalSpace (sp64) :=
  propLogic80 _ _ _ fact606 fact764 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : NormalSpace (sp16) :=
  propLogic45 _ _ _ fact751 fact765 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(CompletelyNormalSpace (sp64)) :=
  propLogic32 _ _ fact613 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic44 _ _ _ fact751 fact767 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(PerfectlyNormalSpace (sp64)) :=
  propLogic13 _ _ fact615 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic46 _ _ _ fact751 fact769 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : PreconnectedSpace (sp64) :=
  propLogic3 _ _ fact754 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : PreconnectedSpace (sp16) :=
  propLogic43 _ _ _ fact751 fact771 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : ¬(LocallyConnectedSpace (sp64)) :=
  propLogic32 _ _ fact626 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : ¬(LocallyConnectedSpace (sp16)) :=
  propLogic46 _ _ _ fact751 fact773 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : ¬(LocallyPathConnectedSpace (sp64)) :=
  propLogic32 _ _ fact628 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic46 _ _ _ fact751 fact775
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic47 _ _ fact751 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  propLogic24 _ _ fact751 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic1 _ _ fact778 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  propLogic47 _ _ fact751 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic47 _ _ fact751 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic0 _ _ fact781 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic1 _ _ fact757 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic47 _ _ fact751 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic0 _ _ fact752 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp16)))

private theorem fact786 : ¬(WeaklyLocallyCompactSpace (sp64)) :=
  propLogic107 _ _ fact649 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : ¬(WeaklyLocallyCompactSpace (sp16)) :=
  propLogic46 _ _ _ fact751 fact786
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : ¬(DiscreteTopology (sp16)) :=
  propLogic0 _ _ fact787 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic0 _ _ fact770 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic0 _ _ fact789 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic105 _ _ fact646 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : TopologyByExample.CountablyMetacompactSpace (sp16) :=
  propLogic43 _ _ _ fact751 fact791
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : ¬(CompactSpace (sp64)) :=
  propLogic32 _ _ fact649 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(CompactSpace (sp16)) :=
  propLogic44 _ _ _ fact751 fact793 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : ¬(ParacompactSpace (sp64)) :=
  propLogic13 _ _ fact648 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(ParacompactSpace (sp16)) :=
  propLogic46 _ _ _ fact751 fact795 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : T0Space (sp69) :=
  propLogic105 _ _ fact228 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : T1Space (sp69) :=
  propLogic105 _ _ fact225 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : T2Space (sp69) :=
  propLogic4 _ _ fact224 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : ¬(T25Space (sp69)) :=
  propLogic107 _ _ fact238 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  propLogic107 _ _ fact239 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(RegularSpace (sp69)) :=
  propLogic32 _ _ fact411 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(CompletelyRegularSpace (sp69)) :=
  propLogic107 _ _ fact240 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(NormalSpace (sp69)) :=
  propLogic32 _ _ fact241 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(CompletelyNormalSpace (sp69)) :=
  propLogic32 _ _ fact244 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(PerfectlyNormalSpace (sp69)) :=
  propLogic13 _ _ fact414 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : TopologyByExample.PathPreconnectedSpace (sp69) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : PreconnectedSpace (sp69) :=
  propLogic3 _ _ fact807 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : TopologyByExample.ArcConnectedSpace (sp69) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(LocallyConnectedSpace (sp69)) :=
  propLogic32 _ _ fact278 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(LocallyPathConnectedSpace (sp69)) :=
  propLogic32 _ _ fact419 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp69)) :=
  propLogic0 _ _ fact811 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  have _h1592 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic1 _ _ fact813 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  have _h1597 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

private theorem fact816 : ¬(Subsingleton (sp69)) :=
  propLogic1 _ _ fact813 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic48 _ _ _ fact807 fact816 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic32 _ _ fact435 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : ¬(DiscreteTopology (sp69)) :=
  propLogic0 _ _ fact818 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic9 _ _ _ fact808 fact819 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic0 _ _ fact800 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : ¬(ZeroDimensionalSpace (sp69)) :=
  have _h1612 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  have _h1615 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic32 _ _ fact437 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterNonUrysohnBouquet :=
    TopologyByExample.KnasterNonUrysohnBouquet.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic105 _ _ fact825 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(CompactSpace (sp69)) :=
  propLogic32 _ _ fact281 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(ParacompactSpace (sp69)) :=
  propLogic13 _ _ fact284 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(T0Space (sp23)) :=
  propLogic107 _ _ fact564 («conditional_rule.uniform-cone-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(T1Space (sp23)) :=
  propLogic107 _ _ fact565 («conditional_rule.uniform-cone-t1» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(T2Space (sp23)) :=
  propLogic32 _ _ fact566 («conditional_rule.uniform-cone-t2-reflection» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : ¬(T25Space (sp23)) :=
  propLogic107 _ _ fact567 («conditional_rule.uniform-cone-urysohn» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic107 _ _ fact568 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : RegularSpace (sp23) :=
  propLogic4 _ _ fact569 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : CompletelyRegularSpace (sp23) :=
  propLogic105 _ _ fact570 («conditional_rule.uniform-cone-completely-regular» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(NormalSpace (sp23)) :=
  propLogic32 _ _ fact571 («conditional_rule.uniform-cone-normal-reflection» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic32 _ _ fact572 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic13 _ _ fact573 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : TopologyByExample.PathPreconnectedSpace (sp23) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : PreconnectedSpace (sp23) :=
  propLogic3 _ _ fact839 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : TopologyByExample.ArcConnectedSpace (sp23) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(LocallyConnectedSpace (sp23)) :=
  propLogic32 _ _ fact577 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic32 _ _ fact578 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic0 _ _ fact843 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp23)))

private theorem condition845 : Nonempty (sp55) := by
  have h1658 : Nonempty (sp55) := inferInstance
  exact h1658

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  have _h1659 : Nonempty (sp55) := condition845
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic1 _ _ fact846 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  have _h1664 : Nonempty (sp55) := condition845
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic1 _ _ fact830 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic1 _ _ fact830 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic1 _ _ fact831 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(ZeroDimensionalSpace (sp23)) :=
  have _h1673 : Nonempty (sp55) := condition845
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  have _h1676 : Nonempty (sp55) := condition845
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic32 _ _ fact591 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(DiscreteTopology (sp23)) :=
  propLogic0 _ _ fact854 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic32 _ _ fact592 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic105 _ _ fact594 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(CompactSpace (sp23)) :=
  propLogic32 _ _ fact595 («conditional_rule.uniform-cone-compact-reflection» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(ParacompactSpace (sp23)) :=
  propLogic13 _ _ fact596 («conditional_rule.uniform-cone-paracompact» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(T0Space (sp15)) :=
  propLogic47 _ _ fact751 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(T1Space (sp15)) :=
  propLogic1 _ _ fact860 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(T2Space (sp15)) :=
  propLogic1 _ _ fact861 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(T25Space (sp15)) :=
  propLogic1 _ _ fact862 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic0 _ _ fact863 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : RegularSpace (sp15) :=
  propLogic45 _ _ _ fact751 fact760 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : CompletelyRegularSpace (sp15) :=
  propLogic43 _ _ _ fact751 fact762 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : NormalSpace (sp15) :=
  propLogic45 _ _ _ fact751 fact765 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic44 _ _ _ fact751 fact767 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic46 _ _ _ fact751 fact769 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : PreconnectedSpace (sp15) :=
  propLogic43 _ _ _ fact751 fact771 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : TopologyByExample.PathPreconnectedSpace (sp15) :=
  propLogic45 _ _ _ fact751 fact754 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : TopologyByExample.ArcConnectedSpace (sp64) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : TopologyByExample.ArcConnectedSpace (sp15) :=
  propLogic43 _ _ _ fact751 fact872 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(LocallyConnectedSpace (sp15)) :=
  propLogic46 _ _ _ fact751 fact773 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic46 _ _ _ fact751 fact775
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic47 _ _ fact751 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  propLogic24 _ _ fact751 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic1 _ _ fact877 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  propLogic47 _ _ fact751 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic47 _ _ fact751 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic0 _ _ fact880 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic1 _ _ fact881 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic47 _ _ fact751 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic0 _ _ fact860 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp15)))

private theorem fact885 : ¬(WeaklyLocallyCompactSpace (sp15)) :=
  propLogic46 _ _ _ fact751 fact786
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : ¬(DiscreteTopology (sp15)) :=
  propLogic0 _ _ fact885 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic0 _ _ fact869 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic0 _ _ fact887 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : TopologyByExample.CountablyMetacompactSpace (sp15) :=
  propLogic43 _ _ _ fact751 fact791
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(CompactSpace (sp15)) :=
  propLogic44 _ _ _ fact751 fact793 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(ParacompactSpace (sp15)) :=
  propLogic46 _ _ _ fact751 fact795 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : T0Space TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  propLogic3 _ _ fact598 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : T0Space (sp64) :=
  propLogic105 _ _ fact892 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : T1Space (sp64) :=
  propLogic105 _ _ fact598 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : T2Space (sp64) :=
  propLogic4 _ _ fact597 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  propLogic6 _ _ _ fact608 fact892 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : T25Space TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  propLogic4 _ _ fact896 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : T25Space (sp64) :=
  propLogic105 _ _ fact897 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : TopologyByExample.FunctionallyHausdorffSpace (sp64) :=
  propLogic105 _ _ fact896 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact775 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  have _h1773 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic1 _ _ fact901 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h1778 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

private theorem fact904 : ¬(Subsingleton (sp64)) :=
  propLogic1 _ _ fact901 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  propLogic48 _ _ _ fact754 fact904 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic0 _ _ fact648 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic32 _ _ fact906 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : ¬(DiscreteTopology (sp64)) :=
  propLogic0 _ _ fact907 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic9 _ _ _ fact771 fact908 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic1 _ _ fact909 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : ¬(ZeroDimensionalSpace (sp64)) :=
  have _h1795 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  have _h1798 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic0 _ _ fact906 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic32 _ _ fact913 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : T1Space (sp78) :=
  (by
    let I := ℕ
    exact (TopologyByExample.LineWithOrigins.t1Space))

private theorem condition916 : Nonempty (sp78) := by
  have h1808 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h1808
  have h1809 : Nontrivial ℕ := (by
    let I := ℕ
    let h_infinite := h1808
    exact (inferInstance))
  let : Nontrivial ℕ := h1809
  have h1810 : Nonempty ℕ := (by
    let I := ℕ
    let h_infinite := h1808
    let h_nontrivial := h1809
    exact (inferInstance))
  let : Nonempty ℕ := h1810
  have h1807 : Nonempty (sp78) := (by
    let I := ℕ
    let h_infinite := h1808
    let h_nontrivial := h1809
    let h_nonempty := h1810
    exact (inferInstance))
  exact h1807

private theorem fact917 : TopologyByExample.HasClosedPoint (sp78) :=
  have _h1811 : Nonempty (sp78) := condition916
  propLogic3 _ _ fact915 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : ¬(T0Space (sp2)) :=
  propLogic149 _ _ _ _ _ Shared00.fact748 fact917 Shared00.fact757 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(T1Space (sp2)) :=
  propLogic149 _ _ _ _ _ Shared00.fact748 fact917 Shared00.fact758 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : TopologyByExample.PathPreconnectedSpace (sp78) :=
  (by
    let I := ℕ
    exact (TopologyByExample.LineWithOrigins.pathPreconnectedSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(TopologyByExample.ArcConnectedSpace (sp78)) :=
  have h1820 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h1820
  have h1821 : Nontrivial ℕ := (by
    let I := ℕ
    let h_infinite := h1820
    exact (inferInstance))
  let : Nontrivial ℕ := h1821
  (by
    let I := ℕ
    let h_infinite := h1820
    let h_nontrivial := h1821
    exact (TopologyByExample.not_arcConnectedSpace_lineWithOrigins))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(T2Space (sp78)) :=
  propLogic10 _ _ _ fact920 fact921 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(T2Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact922 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(T25Space (sp78)) :=
  propLogic1 _ _ fact922 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : ¬(T25Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact924 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp78)) :=
  propLogic0 _ _ fact924 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact917 fact926
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

private theorem fact928 : ¬(TopologyByExample.SemiregularSpace (sp78)) :=
  have h1835 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h1835
  have h1836 : Nontrivial ℕ := (by
    let I := ℕ
    let h_infinite := h1835
    exact (inferInstance))
  let : Nontrivial ℕ := h1836
  (by
    let I := ℕ
    let h_infinite := h1835
    let h_nontrivial := h1836
    exact (TopologyByExample.LineWithOrigins.not_semiregularSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : ¬(RegularSpace (sp78)) :=
  propLogic0 _ _ fact928 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(RegularSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact929 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : ¬(CompletelyRegularSpace (sp78)) :=
  propLogic0 _ _ fact929 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact917 fact931
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : TopologyByExample.CountablyMetacompactSpace (sp78) :=
  (by
    let I := ℕ
    exact (TopologyByExample.LineWithOrigins.countablyMetacompactSpace))

private theorem fact934 : ¬(TopologyByExample.CountablyParacompactSpace (sp78)) :=
  have h1847 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h1847
  (by
    let I := ℕ
    let h_infinite := h1847
    exact (TopologyByExample.LineWithOrigins.not_countablyParacompactSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(NormalSpace (sp78)) :=
  propLogic48 _ _ _ fact933 fact934 (fun _ _ ↦
    «conditional_rule.normal-countably-metacompact-implies-countably-paracompact» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(NormalSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact935 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(CompletelyNormalSpace (sp78)) :=
  propLogic0 _ _ fact935 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : ¬(CompletelyNormalSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact917 fact937
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(PerfectlyNormalSpace (sp78)) :=
  propLogic1 _ _ fact934 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact939
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : PreconnectedSpace (sp78) :=
  propLogic3 _ _ fact920 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : PreconnectedSpace (sp2) :=
  propLogic109 _ _ _ _ _ Shared00.fact748 fact917 Shared00.fact747 fact941
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 fact917 Shared00.fact755 fact920
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(TopologyByExample.ArcConnectedSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact917 fact921 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : TopologyByExample.LocallyArcConnectedSpace (sp78) :=
  (by
    let I := ℕ
    exact (TopologyByExample.locallyArcConnectedSpace_lineWithOrigins))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : LocallyPathConnectedSpace (sp78) :=
  propLogic4 _ _ fact945 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : LocallyConnectedSpace (sp78) :=
  propLogic3 _ _ fact946 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : LocallyConnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 fact917 Shared00.fact752 fact947
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : LocallyPathConnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 fact917 Shared00.fact754 fact946
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : TopologyByExample.LocallyArcConnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 fact917 Shared00.fact750 fact945
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  propLogic196 _ _ _ fact918 fact938 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp2)) (h2 := h2))

private theorem fact952 : ¬(TopologyByExample.PseudocompactSpace (sp78)) :=
  have h1883 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h1883
  have h1884 : Nontrivial ℕ := (by
    let I := ℕ
    let h_infinite := h1883
    exact (inferInstance))
  let : Nontrivial ℕ := h1884
  have h1885 : Nonempty ℕ := (by
    let I := ℕ
    let h_infinite := h1883
    let h_nontrivial := h1884
    exact (inferInstance))
  let : Nonempty ℕ := h1885
  (by
    let I := ℕ
    let h_infinite := h1883
    let h_nontrivial := h1884
    let h_nonempty := h1885
    exact (TopologyByExample.LineWithOrigins.not_pseudocompactSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(TopologyByExample.StronglyConnectedSpace (sp78)) :=
  propLogic1 _ _ fact952 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact953
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic8 _ _ _ fact948 fact954 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp2)))

private theorem fact956 : ¬(Subsingleton (sp78)) :=
  propLogic1 _ _ fact921 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp78)) :=
  propLogic48 _ _ _ fact920 fact956 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact957
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(TotallyDisconnectedSpace (sp78)) :=
  propLogic9 _ _ _ fact941 fact956 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact959
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(TotallySeparatedSpace (sp78)) :=
  propLogic1 _ _ fact922 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact961
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

private theorem fact963 : ¬(IndiscreteTopology (sp78)) :=
  propLogic39 _ _ _ fact945 fact921 (fun _ _ ↦
    «conditional_rule.indiscrete-locally-arc-connected-implies-arc-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(ZeroDimensionalSpace (sp78)) :=
  propLogic9 _ _ _ fact941 fact963 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact964
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(TopologyByExample.ScatteredSpace (sp78)) :=
  propLogic11 _ _ _ fact920 fact953 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact966 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

private theorem fact968 : ¬(TopologyByExample.FullyT4Space (sp78)) :=
  propLogic1 _ _ fact934 (fun _ ↦ «conditional_rule.fully-t4-implies-countably-paracompact» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : ¬(DiscreteTopology (sp78)) :=
  propLogic0 _ _ fact968 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(DiscreteTopology (sp2)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact917 fact969 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : ¬(TopologicalSpace.MetrizableSpace (sp78)) :=
  propLogic0 _ _ fact922 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact971 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp78)) :=
  propLogic0 _ _ fact971 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact917 fact973
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval))) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (ℕ →
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval))) :=
  propLogic3 _ _ fact975 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : TopologyByExample.CountablyMetacompactSpace (sp2) :=
  propLogic109 _ _ _ _ _ Shared00.fact748 fact917 fact976 fact933
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (sp78)))

private theorem fact978 : ¬(TopologyByExample.LocallyRelativelyCompactSpace (sp78)) :=
  have h1936 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h1936
  (by
    let I := ℕ
    let h_infinite := h1936
    exact (TopologyByExample.LineWithOrigins.not_locallyRelativelyCompactSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(CompactSpace (sp78)) :=
  propLogic0 _ _ fact978 (fun _ ↦ «conditional_rule.compact-implies-locally-relatively-compact» (X
    := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : ¬(CompactSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact917 fact979 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(ParacompactSpace (sp78)) :=
  propLogic1 _ _ fact934 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(ParacompactSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact917 fact981 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : T0Space (sp78) :=
  propLogic3 _ _ fact915 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : T0Space (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact917 Shared01.fact755 fact983
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(T1Space (sp29)) :=
  propLogic149 _ _ _ _ _ Shared01.fact757 fact917 Shared01.fact764 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : ¬(T2Space (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact922 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : ¬(T25Space (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact924 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact917 fact926
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(RegularSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact929 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(CompletelyRegularSpace (sp29)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact917 fact931
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(NormalSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact935 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact917 fact937
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact939
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : PreconnectedSpace (sp29) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 fact917 Shared01.fact747 fact941
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : TopologyByExample.PathPreconnectedSpace (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact917 Shared01.fact746 fact920
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact917 fact921 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : LocallyConnectedSpace (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact917 Shared01.fact759 fact947
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : LocallyPathConnectedSpace (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact917 Shared01.fact760 fact946
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : TopologyByExample.LocallyArcConnectedSpace (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact917 Shared01.fact730 fact945
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact953
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic8 _ _ _ fact995 fact1000 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic8 _ _ _ fact997 fact1000 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact957
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact959
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact961
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact964
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact966 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(DiscreteTopology (sp29)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact917 fact969 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact971 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact917 fact973
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 fact917 Shared01.fact750 fact933
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(CompactSpace (sp29)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact917 fact979 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(ParacompactSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact917 fact981 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(TopologyByExample.BiconnectedSpace (sp78)) :=
  propLogic8 _ _ _ fact920 fact953 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(TopologyByExample.HasDispersionPoint (sp78)) :=
  propLogic1 _ _ fact1014 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : T0Space (sp54) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact227 Shared01.fact1003 fact228
    («conditional_rule.wedge-t0» (X := (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(T1Space (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact227 Shared01.fact1004 («conditional_rule.wedge-t1»
    (X := (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : ¬(T2Space (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact227 Shared01.fact1005 («conditional_rule.wedge-t2»
    (X := (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : ¬(T25Space (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact238 («conditional_rule.wedge-urysohn» (X :=
    (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact227 fact239
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(RegularSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact411 («conditional_rule.wedge-regular» (X :=
    (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : ¬(CompletelyRegularSpace (sp54)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact227 fact240
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : ¬(NormalSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact241 («conditional_rule.wedge-normal» (X :=
    (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(CompletelyNormalSpace (sp54)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact227 fact244
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact414
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : PreconnectedSpace (sp54) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact227 Shared01.fact1020 fact250
    («conditional_rule.wedge-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(TopologyByExample.PathPreconnectedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact254 («conditional_rule.wedge-path-connected»
    (X := (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact227 fact416 («conditional_rule.wedge-arc-connected»
    (X := (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(LocallyConnectedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact278
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(LocallyPathConnectedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact419
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact421
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : TopologyByExample.HasDispersionPoint (sp54) :=
  propLogic201 _ _ _ _ _ _ _ Shared01.fact1029 fact227 Shared01.fact1038 fact225 Shared01.fact1022
    fact248 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : TopologyByExample.BiconnectedSpace (sp54) :=
  propLogic3 _ _ fact1032 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact253
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact227 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact280
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact427
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(ZeroDimensionalSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact429
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact431 («conditional_rule.wedge-scattered» (X
    := (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(DiscreteTopology (sp54)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact227 fact279 («conditional_rule.wedge-discrete» (X :=
    (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact435 («conditional_rule.wedge-metrizable» (X
    := (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact227 fact437
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact227 Shared01.fact1025 fact825
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(CompactSpace (sp54)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact227 fact281 («conditional_rule.wedge-compact» (X :=
    (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(ParacompactSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact227 fact284 («conditional_rule.wedge-paracompact» (X
    := (Prop)) (Y := (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : T0Space (sp42) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1003 fact892
    («conditional_rule.wedge-t0» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(T1Space (sp42)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1004 («conditional_rule.wedge-t1»
    (X := (Prop)) (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : ¬(T2Space (sp42)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1005 («conditional_rule.wedge-t2»
    (X := (Prop)) (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(T25Space (sp42)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(RegularSpace (sp42)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : NormalSpace (sp42) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1021 fact606
    («conditional_rule.wedge-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact600 fact613
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact615
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : PreconnectedSpace (sp42) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1020 fact619
    («conditional_rule.wedge-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(TopologyByExample.PathPreconnectedSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact622 («conditional_rule.wedge-path-connected»
    (X := (Prop)) (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact600 fact624 («conditional_rule.wedge-arc-connected»
    (X := (Prop)) (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(LocallyConnectedSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact626
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact628
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic0 _ _ fact628 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact1061
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : TopologyByExample.HasDispersionPoint (sp42) :=
  propLogic201 _ _ _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1038 fact598 Shared01.fact1022
    fact617 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : TopologyByExample.BiconnectedSpace (sp42) :=
  propLogic3 _ _ fact1063 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact621
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : ¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic9 _ _ _ fact619 fact639 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact1067
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(TotallySeparatedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic1 _ _ fact1067 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact1069
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

private theorem fact1071 : ¬(IndiscreteTopology TopologyByExample.KnasterOmegaOneTychonoffBouquet)
    :=
  propLogic0 _ _ fact615 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : ¬(ZeroDimensionalSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic9 _ _ _ fact619 fact1071 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact1072
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) :=
  propLogic11 _ _ _ fact618 fact621 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact1074 («conditional_rule.wedge-scattered» (X
    := (Prop)) (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(DiscreteTopology (sp42)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact600 fact639 («conditional_rule.wedge-discrete» (X :=
    (Prop)) (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact906 («conditional_rule.wedge-metrizable» (X
    := (Prop)) (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact600 fact913
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact600 Shared01.fact1025 fact646
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(CompactSpace (sp42)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact600 fact649 («conditional_rule.wedge-compact» (X :=
    (Prop)) (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(ParacompactSpace (sp42)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact600 fact648 («conditional_rule.wedge-paracompact» (X
    := (Prop)) (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : T0Space (sp62) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1003 Shared02.fact575
    («conditional_rule.wedge-t0» (X := (Prop)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : ¬(T1Space (sp62)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (Prop)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(T2Space (sp62)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1005
    («conditional_rule.wedge-t2» (X := (Prop)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(T25Space (sp62)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp62)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(RegularSpace (sp62)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (Prop)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : ¬(CompletelyRegularSpace (sp62)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : NormalSpace (sp62) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1021 Shared02.fact567
    («conditional_rule.wedge-normal» (X := (Prop)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : CompletelyNormalSpace (sp62) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1015 Shared02.fact566
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1033
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : PreconnectedSpace (sp62) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1020 Shared02.fact570
    («conditional_rule.wedge-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact586
    («conditional_rule.wedge-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact562
    («conditional_rule.wedge-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(LocallyConnectedSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact583
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(LocallyPathConnectedSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact582
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact580
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : TopologyByExample.HasDispersionPoint (sp62) :=
  propLogic201 _ _ _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1038 Shared02.fact574
    Shared01.fact1022 Shared02.fact556 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop))
    (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : TopologyByExample.BiconnectedSpace (sp62) :=
  propLogic3 _ _ fact1098 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact585
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact588
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact590
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact592
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact589
    («conditional_rule.wedge-scattered» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(DiscreteTopology (sp62)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact560
    («conditional_rule.wedge-discrete» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact559
    («conditional_rule.wedge-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact564
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared01.fact1025 Shared02.fact572
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(CompactSpace (sp62)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact563
    («conditional_rule.wedge-compact» (X := (Prop)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : ¬(ParacompactSpace (sp62)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared02.fact578 Shared02.fact558
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1112 : Nonempty TopologyByExample.LeftRay := by
  have h2202 : Nonempty TopologyByExample.LeftRay := ⟨(⊥ : TopologyByExample.LeftRay)⟩
  exact h2202

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard08
