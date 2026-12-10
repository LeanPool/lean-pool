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
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.HausdorffNormalCompactParacompactSpaces
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLexicographicOrder
public import LeanPool.TopologyByExample.Spaces.LongLexicographicProduct
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart01
import LeanPool.TopologyByExample.Spaces.MisraPart02
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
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
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.UniqueSequentialLimits
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard09

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := (TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := (TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.PathlessCone
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := (TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := (OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := (TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := (TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := TopologyByExample.ClosedExtension (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := TopologyByExample.OpenExtension (TopologyByExample.Mysior)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := TopologyByExample.PathlessCone (TopologyByExample.MisraE0)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := TopologyByExample.PathlessCone (TopologyByExample.Mysior)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := TopologyByExample.UniformCone (TopologyByExample.Mysior)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (Bool) ⊕ (TopologyByExample.LongLexicographicProduct)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (WithTopology Bool ⊤) × (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := (unitInterval) ⊕ (TopologyByExample.MADPsiSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp76 := OnePoint TopologyByExample.OpenLongRay

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp77 := (TopologyByExample.MADPsiSpace) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp78 := (ℚ) ⊕ (TopologyByExample.MisraE0)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp79 := (TopologyByExample.Mysior) ⊕ (ℚ)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : TopologyByExample.ScatteredSpace TopologyByExample.MisraE0 := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : T0Space TopologyByExample.MisraE0 :=
  propLogic4 _ _ fact0 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : T0Space (sp64) :=
  propLogic5 _ _ _ fact1 Shared01.fact931 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : T2Space TopologyByExample.MisraE0 := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : T1Space TopologyByExample.MisraE0 :=
  propLogic3 _ _ fact3 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : T1Space (sp64) :=
  propLogic5 _ _ _ fact4 Shared01.fact920 (fun _ _ ↦ «conditional_rule.product-t1.forward» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : T2Space (sp64) :=
  propLogic5 _ _ _ fact3 Shared01.fact919 (fun _ _ ↦ «conditional_rule.product-t2.forward» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(T25Space TopologyByExample.MisraE0) :=
    TopologyByExample.MisraE0.not_t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition8 : Nonempty TopologyByExample.MisraE0 := by
  have h12 : Nonempty TopologyByExample.MisraE0 := inferInstance
  exact h12

private theorem condition9 : Nonempty TopologyByExample.RadialPlane := by
  have h14 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h14

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact10 : ¬(T25Space (sp64)) :=
  have _h13 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h15 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact7 («conditional_rule.product-urysohn» (X := (TopologyByExample.MisraE0))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact11 : ¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.MisraE0)
    :=
  propLogic0 _ _ fact7 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  have _h20 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h21 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact11 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(RegularSpace TopologyByExample.MisraE0) :=
  propLogic12 _ _ _ fact1 fact7 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(RegularSpace (sp64)) :=
  have _h26 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h27 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact13 («conditional_rule.product-regular» (X := (TopologyByExample.MisraE0))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(CompletelyRegularSpace TopologyByExample.MisraE0) :=
  propLogic38 _ _ _ fact1 fact11 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(CompletelyRegularSpace (sp64)) :=
  have _h32 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h33 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact15 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : TopologyByExample.MetacompactSpace TopologyByExample.MisraE0 :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : TopologyByExample.CountablyMetacompactSpace TopologyByExample.MisraE0 :=
  propLogic3 _ _ fact17 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(TopologyByExample.CountablyParacompactSpace TopologyByExample.MisraE0)
    := TopologyByExample.MisraE0.not_countablyParacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(NormalSpace TopologyByExample.MisraE0) :=
  propLogic48 _ _ _ fact18 fact19 (fun _ _ ↦
    «conditional_rule.normal-countably-metacompact-implies-countably-paracompact» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(NormalSpace (sp64)) :=
  have _h40 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic28 _ _ fact20 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(CompletelyNormalSpace TopologyByExample.MisraE0) :=
  propLogic0 _ _ fact20 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(CompletelyNormalSpace (sp64)) :=
  have _h45 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic28 _ _ fact22 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(PerfectlyNormalSpace TopologyByExample.MisraE0) :=
  propLogic1 _ _ fact19 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(PerfectlyNormalSpace (sp64)) :=
  have _h50 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic28 _ _ fact24 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

private theorem fact26 : TopologyByExample.PSpace TopologyByExample.MisraE0 := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologyByExample.PseudocompactSpace TopologyByExample.MisraE0) :=
    TopologyByExample.MisraE0.not_pseudocompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.MisraE0) :=
  propLogic1 _ _ fact27 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(PreconnectedSpace TopologyByExample.MisraE0) :=
  propLogic12 _ _ _ fact26 fact28 (fun _ _ ↦
    «conditional_rule.p-space-connected-strongly-connected» (X := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(PreconnectedSpace (sp64)) :=
  have _h57 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h58 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact29 («conditional_rule.product-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.MisraE0) :=
  propLogic8 _ _ _ fact0 fact28 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  have _h63 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h64 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact31 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact32 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : TotallyDisconnectedSpace TopologyByExample.MisraE0 :=
  propLogic41 _ _ _ fact0 fact4 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : ¬(TopologyByExample.FullyT4Space TopologyByExample.MisraE0) :=
  propLogic1 _ _ fact19 (fun _ ↦ «conditional_rule.fully-t4-implies-countably-paracompact» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(DiscreteTopology TopologyByExample.MisraE0) :=
  propLogic0 _ _ fact35 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(LocallyConnectedSpace TopologyByExample.MisraE0) :=
  propLogic39 _ _ _ fact34 fact36 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(LocallyConnectedSpace (sp64)) :=
  have _h77 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h78 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact37 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(LocallyPathConnectedSpace TopologyByExample.MisraE0) :=
  propLogic1 _ _ fact37 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(LocallyPathConnectedSpace (sp64)) :=
  have _h83 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h84 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact39 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact40 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(Subsingleton TopologyByExample.MisraE0) :=
  propLogic1 _ _ fact36 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic167 _ _ _ fact42 Shared01.fact930
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic1 _ _ fact43 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h95 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h96 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact28 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  have _h99 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h100 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic97 _ _ _ Shared01.fact933 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(TotallyDisconnectedSpace (sp64)) :=
  have _h103 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h104 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic97 _ _ _ Shared01.fact932 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(TotallySeparatedSpace TopologyByExample.MisraE0) :=
  propLogic0 _ _ fact7 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(TotallySeparatedSpace (sp64)) :=
  have _h109 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h110 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact48 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(ZeroDimensionalSpace TopologyByExample.MisraE0) :=
  propLogic48 _ _ _ fact1 fact48 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(ZeroDimensionalSpace (sp64)) :=
  have _h115 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h116 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact50 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  have _h119 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h120 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic97 _ _ _ Shared01.fact929 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(DiscreteTopology (sp64)) :=
  have _h123 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic28 _ _ fact36 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.MisraE0) :=
  propLogic0 _ _ fact24 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  have _h128 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h129 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact54 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.MisraE0)
    :=
  propLogic0 _ _ fact54 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  have _h134 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h135 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact56 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(TopologyByExample.CountablyMetacompactSpace (sp64)) :=
  have _h138 : Nonempty TopologyByExample.MisraE0 := condition8
  propLogic28 _ _ Shared01.fact913 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

private theorem fact59 : ¬(CountablyCompactSpace TopologyByExample.MisraE0) :=
  propLogic0 _ _ fact19 (fun _ ↦ «conditional_rule.countably-compact-implies-countably-paracompact»
    (X := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(CompactSpace TopologyByExample.MisraE0) :=
  propLogic0 _ _ fact59 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : ¬(CompactSpace (sp64)) :=
  have _h145 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h146 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic100 _ _ _ fact60 («conditional_rule.product-compact» (X := (TopologyByExample.MisraE0))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : ¬(ParacompactSpace TopologyByExample.MisraE0) :=
  propLogic1 _ _ fact19 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : ¬(ParacompactSpace (sp64)) :=
  have _h151 : Nonempty TopologyByExample.RadialPlane := condition9
  propLogic28 _ _ fact62 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition64 : Nonempty TopologyByExample.NaturalsContinuumPower := by
  have h155 : Nonempty TopologyByExample.NaturalsContinuumPower := inferInstance
  exact h155

private theorem fact65 : TopologyByExample.HasClosedPoint TopologyByExample.NaturalsContinuumPower
    :=
  have _h156 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic3 _ _ Shared02.fact664 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point»
    (X := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : ¬(T0Space (sp48)) :=
  propLogic47 _ _ fact65 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : ¬(T1Space (sp48)) :=
  propLogic1 _ _ fact66 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : ¬(T2Space (sp48)) :=
  propLogic1 _ _ fact67 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(T25Space (sp48)) :=
  propLogic1 _ _ fact68 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic0 _ _ fact69 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : RegularSpace (sp48) :=
  propLogic45 _ _ _ fact65 Shared02.fact670 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : CompletelyRegularSpace (sp48) :=
  propLogic43 _ _ _ fact65 Shared02.fact658
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : ¬(NormalSpace (sp48)) :=
  propLogic46 _ _ _ fact65 Shared02.fact655 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic44 _ _ _ fact65 Shared02.fact656
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic46 _ _ _ fact65 Shared02.fact669
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

private theorem fact76 : ¬(SecondCountableTopology TopologyByExample.NaturalsContinuumPower) :=
  propLogic1 _ _ Shared02.fact651 (fun _ ↦
    «conditional_rule.second-countable-implies-first-countable» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

private theorem fact77 : ¬(IndiscreteTopology TopologyByExample.NaturalsContinuumPower) :=
  propLogic0 _ _ fact76 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(PreconnectedSpace TopologyByExample.NaturalsContinuumPower) :=
  propLogic38 _ _ _ Shared02.fact657 fact77 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(PreconnectedSpace (sp48)) :=
  propLogic44 _ _ _ fact65 fact78 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.NaturalsContinuumPower) :=
  propLogic1 _ _ fact78 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(TopologyByExample.PathPreconnectedSpace (sp48)) :=
  propLogic46 _ _ _ fact65 fact80 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.NaturalsContinuumPower) :=
  propLogic0 _ _ fact80 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.ArcConnectedSpace (sp48)) :=
  propLogic44 _ _ _ fact65 fact82 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

private theorem fact84 : ¬(AlexandrovDiscrete TopologyByExample.NaturalsContinuumPower) :=
  propLogic0 _ _ Shared02.fact651 (fun _ ↦ «conditional_rule.alexandrov-implies-first-countable» (X
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(LocallyConnectedSpace TopologyByExample.NaturalsContinuumPower) :=
  propLogic39 _ _ _ Shared02.fact657 fact84 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-alexandrov» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(LocallyConnectedSpace (sp48)) :=
  propLogic46 _ _ _ fact65 fact85 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(LocallyPathConnectedSpace TopologyByExample.NaturalsContinuumPower) :=
  propLogic1 _ _ fact85 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(LocallyPathConnectedSpace (sp48)) :=
  propLogic46 _ _ _ fact65 fact87 («conditional_rule.indiscrete-loop-blowup-locally-path-connected»
    (X := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic47 _ _ fact65 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic24 _ _ fact65 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact90 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  propLogic47 _ _ fact65 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic47 _ _ fact65 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic0 _ _ fact93 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic1 _ _ fact94 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : ¬(ZeroDimensionalSpace (sp48)) :=
  propLogic47 _ _ fact65 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  propLogic0 _ _ fact66 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(WeaklyLocallyCompactSpace (sp48)) :=
  propLogic46 _ _ _ fact65 Shared02.fact661
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact98 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic0 _ _ fact75 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic0 _ _ fact100 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(TopologyByExample.CountablyMetacompactSpace (sp48)) :=
  propLogic44 _ _ _ fact65 Shared02.fact659
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(CompactSpace TopologyByExample.NaturalsContinuumPower) :=
  propLogic0 _ _ Shared02.fact661 (fun _ ↦
    «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : ¬(CompactSpace (sp48)) :=
  propLogic44 _ _ _ fact65 fact103 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(ParacompactSpace (sp48)) :=
  propLogic46 _ _ _ fact65 Shared02.fact668 («conditional_rule.indiscrete-loop-blowup-paracompact»
    (X := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : T0Space (sp53) :=
  propLogic105 _ _ Shared02.fact665 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : T0Space (sp20) :=
  propLogic138 _ _ _ Shared02.fact665 fact106 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : T1Space (sp53) :=
  propLogic105 _ _ Shared02.fact664 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : T1Space (sp20) :=
  propLogic138 _ _ _ Shared02.fact664 fact108 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : T2Space (sp53) :=
  propLogic4 _ _ Shared02.fact663 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : T2Space (sp20) :=
  propLogic138 _ _ _ Shared02.fact663 fact110 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : T25Space (sp53) :=
  propLogic105 _ _ Shared02.fact677 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : T25Space (sp20) :=
  propLogic138 _ _ _ Shared02.fact677 fact112 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : TopologyByExample.FunctionallyHausdorffSpace (sp53) :=
  propLogic105 _ _ Shared02.fact666 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : TopologyByExample.FunctionallyHausdorffSpace (sp20) :=
  propLogic138 _ _ _ Shared02.fact666 fact114 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : RegularSpace (sp53) :=
  propLogic4 _ _ Shared02.fact670 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : RegularSpace (sp20) :=
  propLogic138 _ _ _ Shared02.fact670 fact116 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : CompletelyRegularSpace (sp53) :=
  propLogic105 _ _ Shared02.fact658 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : CompletelyRegularSpace (sp20) :=
  propLogic138 _ _ _ Shared02.fact658 fact118 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(NormalSpace (sp20)) :=
  propLogic100 _ _ _ Shared02.fact655 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic100 _ _ _ Shared02.fact656 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic100 _ _ _ Shared02.fact669 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

private theorem condition123 : Nonempty (sp53) := by
  have h273 : Nonempty (sp53) := inferInstance
  exact h273

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(PreconnectedSpace (sp20)) :=
  have _h272 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  have _h274 : Nonempty (sp53) := condition123
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(TopologyByExample.PathPreconnectedSpace (sp20)) :=
  have _h277 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  have _h278 : Nonempty (sp53) := condition123
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic0 _ _ fact125 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(LocallyConnectedSpace (sp20)) :=
  propLogic100 _ _ _ fact85 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic100 _ _ _ fact87 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.NaturalsContinuumPower) :=
  propLogic0 _ _ fact87 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic100 _ _ _ fact129 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic0 _ _ fact124 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : TopologyByExample.PathPreconnectedSpace (sp53) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  have _h299 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(Subsingleton (sp53)) :=
  propLogic1 _ _ fact133 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  propLogic48 _ _ _ fact132 fact134 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic97 _ _ _ fact135 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic12 _ _ _ fact109 fact136 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(TopologyByExample.StronglyConnectedSpace (sp20)) :=
  have _h306 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  have _h307 : Nonempty (sp53) := condition123
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : PreconnectedSpace (sp53) :=
  propLogic3 _ _ fact132 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic32 _ _ Shared02.fact652 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(DiscreteTopology (sp53)) :=
  propLogic0 _ _ fact140 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic9 _ _ _ fact139 fact141 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic97 _ _ _ fact142 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic1 _ _ fact142 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic97 _ _ _ fact144 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(ZeroDimensionalSpace (sp53)) :=
  have _h325 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic97 _ _ _ fact146 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic100 _ _ _ Shared02.fact673 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(DiscreteTopology (sp20)) :=
  propLogic100 _ _ _ Shared02.fact662 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic100 _ _ _ Shared02.fact652 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic100 _ _ _ Shared02.fact653 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(TopologyByExample.CountablyMetacompactSpace (sp20)) :=
  propLogic100 _ _ _ Shared02.fact659 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(CompactSpace (sp20)) :=
  propLogic100 _ _ _ fact103 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(ParacompactSpace (sp20)) :=
  propLogic100 _ _ _ Shared02.fact668 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (sp53)))

private theorem fact155 : TopologyByExample.HasClosedPoint (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic25 _ («conditional_rule.pathless-cone-has-closed-point» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(T0Space (sp24)) :=
  propLogic47 _ _ fact155 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(T1Space (sp24)) :=
  propLogic1 _ _ fact156 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(T2Space (sp24)) :=
  propLogic1 _ _ fact157 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(T25Space (sp24)) :=
  propLogic1 _ _ fact158 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic0 _ _ fact159 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp24)))

private theorem fact161 : RegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic105 _ _ Shared02.fact670 («conditional_rule.pathless-cone-regular» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : RegularSpace (sp24) :=
  propLogic45 _ _ _ fact155 fact161 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact163 : CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic4 _ _ Shared02.fact658 (fun _ ↦ «conditional_rule.pathless-cone-completely-regular» (X
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : CompletelyRegularSpace (sp24) :=
  propLogic43 _ _ _ fact155 fact163 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact165 : ¬(NormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic32 _ _ Shared02.fact660 («conditional_rule.pathless-cone-normal-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(NormalSpace (sp24)) :=
  propLogic46 _ _ _ fact155 fact165 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact167 : ¬(CompletelyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic32 _ _ Shared02.fact656 («conditional_rule.pathless-cone-completely-normal-reflection»
    (X := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic44 _ _ _ fact155 fact167 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact169 : ¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic32 _ _ Shared02.fact669 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic46 _ _ _ fact155 fact169 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact171 : PreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : PreconnectedSpace (sp24) :=
  propLogic43 _ _ _ fact155 fact171 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact173 : TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic4 _ _ Shared02.fact676 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

private theorem fact174 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h384 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic24 _ _ Shared02.fact663 («conditional_rule.pathless-cone-not-biconnected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

private theorem fact175 : ¬(Subsingleton (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic1 _ _ fact174 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact176 : ¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic2 _ _ _ fact173 fact175 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(TopologyByExample.PathPreconnectedSpace (sp24)) :=
  propLogic46 _ _ _ fact155 fact176 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact178 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic0 _ _ fact176 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(TopologyByExample.ArcConnectedSpace (sp24)) :=
  propLogic44 _ _ _ fact155 fact178 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact180 : ¬(LocallyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic32 _ _ fact85 («conditional_rule.pathless-cone-locally-connected-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(LocallyConnectedSpace (sp24)) :=
  propLogic46 _ _ _ fact155 fact180 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact182 : ¬(LocallyPathConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic1 _ _ fact180 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic46 _ _ _ fact155 fact182
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic47 _ _ fact155 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  propLogic24 _ _ fact155 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact185 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  propLogic47 _ _ fact155 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic47 _ _ fact155 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic0 _ _ fact188 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic1 _ _ fact189 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic47 _ _ fact155 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic0 _ _ fact156 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp24)))

private theorem fact193 : ¬(WeaklyLocallyCompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic32 _ _ fact103 («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

private theorem fact194 : ¬(WeaklyLocallyCompactSpace (sp24)) :=
  propLogic46 _ _ _ fact155 fact193
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(DiscreteTopology (sp24)) :=
  propLogic0 _ _ fact194 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic0 _ _ fact170 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic0 _ _ fact196 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp24)))

private theorem fact198 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic32 _ _ Shared02.fact659
    («conditional_rule.pathless-cone-countably-metacompact-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : ¬(TopologyByExample.CountablyMetacompactSpace (sp24)) :=
  propLogic44 _ _ _ fact155 fact198
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact200 : ¬(CompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic13 _ _ fact103 («conditional_rule.pathless-cone-compact» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(CompactSpace (sp24)) :=
  propLogic44 _ _ _ fact155 fact200 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact202 : ¬(ParacompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic13 _ _ Shared02.fact668 («conditional_rule.pathless-cone-paracompact» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(ParacompactSpace (sp24)) :=
  propLogic46 _ _ _ fact155 fact202 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact204 : T0Space (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic105 _ _ Shared02.fact665 («conditional_rule.pathless-cone-t0» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : T0Space (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact155 Shared01.fact1119 fact204
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

private theorem fact206 : T1Space (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic105 _ _ Shared02.fact664 («conditional_rule.pathless-cone-t1» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : T1Space (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact155 Shared01.fact1105 fact206
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

private theorem fact208 : T2Space (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic4 _ _ Shared02.fact663 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : T2Space (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact155 Shared01.fact1104 fact208
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

private theorem fact210 : T25Space (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic105 _ _ Shared02.fact677 («conditional_rule.pathless-cone-urysohn» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : T25Space (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact155 Shared01.fact1123 fact210
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

private theorem fact212 : TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic105 _ _ Shared02.fact666 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : TopologyByExample.FunctionallyHausdorffSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact155 Shared01.fact1103 fact212
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : RegularSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact155 Shared01.fact1091 fact161
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : CompletelyRegularSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact155 Shared01.fact1092 fact163
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(NormalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact165 («conditional_rule.wedge-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact155 fact167
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact169
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : PreconnectedSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact155 Shared01.fact1094 fact171
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : ¬(TopologyByExample.PathPreconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact176 («conditional_rule.wedge-path-connected»
    (X := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact155 fact178 («conditional_rule.wedge-arc-connected»
    (X := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(LocallyConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact180
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact182
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact224 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic0 _ _ fact182 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact224
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 fact155 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  propLogic12 _ _ _ fact207 fact226 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic12 _ _ _ fact207 fact226 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp17)))

private theorem fact229 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.NaturalsContinuumPower) :=
    TopologyByExample.NaturalsContinuumPower.not_pseudocompactSpace

private theorem fact230 : ¬(TopologyByExample.PseudocompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic32 _ _ fact229 («conditional_rule.pathless-cone-pseudocompact-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

private theorem fact231 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic1 _ _ fact230 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact231
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact233 : ¬(DiscreteTopology (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic0 _ _ fact193 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact234 : ¬(TotallyDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic9 _ _ _ fact171 fact233 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact234
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact236 : ¬(TotallySeparatedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic1 _ _ fact234 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact236
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact238 : ¬(IndiscreteTopology (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic0 _ _ fact169 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact239 : ¬(ZeroDimensionalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic9 _ _ _ fact171 fact238 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact239
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

private theorem fact241 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic8 _ _ _ fact206 fact234 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact241 («conditional_rule.wedge-scattered» (X
    := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(DiscreteTopology (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact155 fact233 («conditional_rule.wedge-discrete» (X :=
    (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

private theorem fact244 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic0 _ _ fact169 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact244 («conditional_rule.wedge-metrizable» (X
    := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

private theorem fact246 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))) :=
  propLogic0 _ _ fact244 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact155 fact246
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(TopologyByExample.CountablyMetacompactSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact155 fact198
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : ¬(CompactSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact155 fact200 («conditional_rule.wedge-compact» (X :=
    (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(ParacompactSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact155 fact202 («conditional_rule.wedge-paracompact» (X
    := (unitInterval)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

private theorem fact251 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.MixedRay)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : ¬(T0Space (sp0)) :=
  propLogic47 _ _ fact251 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : ¬(T1Space (sp0)) :=
  propLogic1 _ _ fact252 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : ¬(T2Space (sp0)) :=
  propLogic1 _ _ fact253 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(T25Space (sp0)) :=
  propLogic1 _ _ fact254 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic0 _ _ fact255 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp0)))

private theorem fact257 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact258 : ¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact257 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : ¬(RegularSpace (sp0)) :=
  propLogic84 _ _ _ fact251 fact258 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact260 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact257 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic120 _ _ _ fact251 fact260 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact262 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared02.fact1040 Shared00.fact549 Shared02.fact1047
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact263 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact257 Shared03.fact578 fact262
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : NormalSpace (sp0) :=
  propLogic81 _ _ _ fact251 fact263 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact265 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared02.fact1040 Shared00.fact546 Shared02.fact1026
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact266 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic185 _ _ _ _ _ Shared03.fact574 fact257 Shared03.fact564 fact265
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : CompletelyNormalSpace (sp0) :=
  propLogic61 _ _ _ fact251 fact266 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact268 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact257 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic84 _ _ _ fact251 fact268 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact270 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared02.fact1040 Shared00.fact554 Shared02.fact1029
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact271 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic185 _ _ _ _ _ Shared03.fact574 fact257 Shared03.fact570 fact270
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : PreconnectedSpace (sp0) :=
  propLogic61 _ _ _ fact251 fact271 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact273 : ¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared02.fact1040 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact274 : ¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact257 fact273 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(TopologyByExample.PathPreconnectedSpace (sp0)) :=
  propLogic84 _ _ _ fact251 fact274 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(TopologyByExample.ArcConnectedSpace (sp0)) :=
  propLogic24 _ _ fact251 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared02.fact1040 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact278 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact257 fact277
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(LocallyConnectedSpace (sp0)) :=
  propLogic84 _ _ _ fact251 fact278 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact280 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared02.fact1040 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact257 fact280
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic84 _ _ _ fact251 fact281
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic47 _ _ fact251 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  propLogic24 _ _ fact251 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic1 _ _ fact284 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic47 _ _ fact251 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic47 _ _ fact251 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic0 _ _ fact287 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic1 _ _ fact288 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic47 _ _ fact251 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic0 _ _ fact252 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp0)))

private theorem fact292 : ¬(WeaklyLocallyCompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared02.fact1040 Shared00.fact574
    («conditional_rule.wedge-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact293 : ¬(WeaklyLocallyCompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact257 fact292
    («conditional_rule.wedge-weakly-locally-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

private theorem fact294 : ¬(WeaklyLocallyCompactSpace (sp0)) :=
  propLogic84 _ _ _ fact251 fact293
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(DiscreteTopology (sp0)) :=
  propLogic0 _ _ fact294 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic0 _ _ fact259 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic0 _ _ fact296 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp0)))

private theorem fact298 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact257 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic120 _ _ _ fact251 fact298
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact300 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact257 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(CompactSpace (sp0)) :=
  propLogic120 _ _ _ fact251 fact300 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact302 : ¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact257 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(ParacompactSpace (sp0)) :=
  propLogic84 _ _ _ fact251 fact302 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact304 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact305 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle)) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared00.fact570 Shared01.fact727
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : T0Space (sp9) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact565 fact305
    («conditional_rule.wedge-t0» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(T1Space (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact560 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(T2Space (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact561 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(T25Space (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact572
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact573
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(RegularSpace (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

private theorem fact313 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle)) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared00.fact549 Shared03.fact392
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : NormalSpace (sp9) :=
  propLogic184 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact578 fact313
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle)) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared00.fact546 Shared03.fact375
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : CompletelyNormalSpace (sp9) :=
  propLogic185 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact564 fact315
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle)) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared00.fact554 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : PreconnectedSpace (sp9) :=
  propLogic185 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact570 fact318
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : ¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : ¬(TopologyByExample.PathPreconnectedSpace (sp9)) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact304 fact320 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic192 _ _ _ _ _ Shared03.fact574 fact304 fact322 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))

private theorem fact324 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(LocallyConnectedSpace (sp9)) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact304 fact324
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

private theorem fact326 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact304 fact326
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

private theorem fact328 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic191 _ _ _ _ _ Shared03.fact574 fact304 fact328
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

private theorem fact330 : T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle)) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared00.fact551 Shared03.fact371
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.WarsawCircle)))

private theorem fact331 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared03.fact373 Shared01.fact707
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact332 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))) :=
  propLogic12 _ _ _ fact330 fact331 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

private theorem condition333 : Nontrivial TopologyByExample.MixedRay := by
  have h698 : Nontrivial TopologyByExample.MixedRay := inferInstance
  exact h698

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  have _h699 : Nontrivial TopologyByExample.MixedRay := condition333
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact570 fact318 fact332
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic1 _ _ fact334 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact583
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact585
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact584
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact586
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact587
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact581
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(DiscreteTopology (sp9)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact571
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact562
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact563
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(TopologyByExample.CountablyMetacompactSpace (sp9)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(CompactSpace (sp9)) :=
  propLogic187 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(ParacompactSpace (sp9)) :=
  propLogic186 _ _ _ _ _ Shared03.fact574 fact304 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : TopologyByExample.HasClosedPoint (sp53) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(T0Space (sp29)) :=
  propLogic47 _ _ fact348 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : ¬(T1Space (sp29)) :=
  propLogic1 _ _ fact349 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : TopologyByExample.PathPreconnectedSpace (sp29) :=
  propLogic45 _ _ _ fact348 fact132 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic24 _ _ fact348 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(T2Space (sp29)) :=
  propLogic10 _ _ _ fact351 fact352 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : ¬(T25Space (sp29)) :=
  propLogic1 _ _ fact353 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  propLogic0 _ _ fact354 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : RegularSpace (sp29) :=
  propLogic45 _ _ _ fact348 fact116 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : CompletelyRegularSpace (sp29) :=
  propLogic43 _ _ _ fact348 fact118 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : ¬(NormalSpace (sp53)) :=
  propLogic32 _ _ Shared02.fact655 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(NormalSpace (sp29)) :=
  propLogic46 _ _ _ fact348 fact358 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic32 _ _ Shared02.fact656 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic44 _ _ _ fact348 fact360 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic13 _ _ Shared02.fact669 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic46 _ _ _ fact348 fact362 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : PreconnectedSpace (sp29) :=
  propLogic43 _ _ _ fact348 fact139 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(LocallyConnectedSpace (sp53)) :=
  propLogic32 _ _ fact85 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(LocallyConnectedSpace (sp29)) :=
  propLogic46 _ _ _ fact348 fact365 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(LocallyPathConnectedSpace (sp53)) :=
  propLogic32 _ _ fact87 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(LocallyPathConnectedSpace (sp29)) :=
  propLogic46 _ _ _ fact348 fact367
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic47 _ _ fact348 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic24 _ _ fact348 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic1 _ _ fact370 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  propLogic47 _ _ fact348 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic47 _ _ fact348 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic0 _ _ fact373 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic1 _ _ fact353 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic47 _ _ fact348 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic0 _ _ fact349 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(WeaklyLocallyCompactSpace (sp53)) :=
  propLogic107 _ _ fact103 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

private theorem fact379 : ¬(WeaklyLocallyCompactSpace (sp29)) :=
  propLogic46 _ _ _ fact348 fact378
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(DiscreteTopology (sp29)) :=
  propLogic0 _ _ fact379 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic0 _ _ fact363 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic0 _ _ fact381 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(TopologyByExample.CountablyMetacompactSpace (sp53)) :=
  propLogic107 _ _ Shared02.fact659 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(TopologyByExample.CountablyMetacompactSpace (sp29)) :=
  propLogic44 _ _ _ fact348 fact383
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(CompactSpace (sp53)) :=
  propLogic32 _ _ fact103 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(CompactSpace (sp29)) :=
  propLogic44 _ _ _ fact348 fact385 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(ParacompactSpace (sp53)) :=
  propLogic13 _ _ Shared02.fact668 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(ParacompactSpace (sp29)) :=
  propLogic46 _ _ _ fact348 fact387 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp53)))

private theorem fact389 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

private theorem fact390 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic47 _ _ Shared00.fact877 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(T0Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact390 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))

private theorem fact392 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic1 _ _ fact390 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(T1Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact392 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))

private theorem fact394 : WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension (ℚ)) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X := (ℚ)))

private theorem fact395 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic45 _ _ _ Shared00.fact877 fact394
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

private theorem fact396 : ¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic46 _ _ _ Shared00.fact877 Shared00.fact901
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.OpenExtension
    (ℚ))))

private theorem fact397 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic39 _ _ _ fact395 fact396 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(T2Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact397 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))

private theorem fact399 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic1 _ _ fact397 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : ¬(T25Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact399 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic0 _ _ fact399 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact389 fact401
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(RegularSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact396 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))

private theorem fact404 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic44 _ _ _ Shared00.fact877 Shared00.fact873
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact389 fact404
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

private theorem fact406 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic45 _ _ _ Shared00.fact877 Shared00.fact898
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : NormalSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact389 Shared03.fact578 fact406
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic43 _ _ _ Shared00.fact877 Shared00.fact872
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : CompletelyNormalSpace (sp13) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact389 Shared03.fact564 fact408
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic46 _ _ _ Shared00.fact877 Shared00.fact900
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact410
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

private theorem fact412 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic43 _ _ _ Shared00.fact877 Shared00.fact874
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.OpenExtension
    (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : PreconnectedSpace (sp13) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact389 Shared03.fact570 fact412
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic45 _ _ _ Shared00.fact877 Shared00.fact899
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : TopologyByExample.PathPreconnectedSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact389 Shared03.fact569 fact414
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic44 _ _ _ Shared00.fact877 Shared00.fact868
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (TopologyByExample.OpenExtension
    (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact389 fact416 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic46 _ _ _ Shared00.fact877 Shared00.fact895
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(LocallyConnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact418
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic46 _ _ _ Shared00.fact877 Shared00.fact896
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact420
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic47 _ _ Shared00.fact877
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact422
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic24 _ _ Shared00.fact877 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic1 _ _ fact424 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  have _h884 : Nontrivial TopologyByExample.MixedRay := condition333
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact389 Shared03.fact570 fact412 fact425
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic1 _ _ fact426 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic47 _ _ Shared00.fact877
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(TopologyByExample.StronglyConnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact428
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic47 _ _ Shared00.fact877
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact430
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic0 _ _ fact430 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact432
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic1 _ _ fact397 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact434
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

private theorem fact436 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic47 _ _ Shared00.fact877 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact436
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic0 _ _ fact390 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact438 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic0 _ _ fact418 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : ¬(DiscreteTopology (sp13)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact389 fact440 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic0 _ _ fact396 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact389 fact442 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))

private theorem fact444 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic0 _ _ fact442 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact389 fact444
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(TopologyByExample.CountablyMetacompactSpace (sp13)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact389 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(CompactSpace (sp13)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact389 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(ParacompactSpace (sp13)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact389 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic26 _ _ Shared00.fact906 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76)) :=
  propLogic184 _ _ _ _ _ fact450 Shared03.fact408 fact451 Shared03.fact941
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : T0Space (sp2) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact565 fact452
    («conditional_rule.wedge-t0» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(T1Space (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact560 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(T2Space (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact561 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : ¬(T25Space (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact572
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact573
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : ¬(RegularSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.OpenExtension
    (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76)) :=
  propLogic184 _ _ _ _ _ fact450 Shared03.fact408 fact460 Shared03.fact468
    («conditional_rule.wedge-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : NormalSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact578 fact461
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

private theorem fact463 : CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic26 _ _ Shared00.fact872 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76)) :=
  propLogic185 _ _ _ _ _ fact450 Shared03.fact408 fact463 Shared03.fact429
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : CompletelyNormalSpace (sp2) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact564 fact464
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (TopologyByExample.OpenExtension
    (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76)) :=
  propLogic185 _ _ _ _ _ fact450 Shared03.fact408 fact467 Shared03.fact437
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : PreconnectedSpace (sp2) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact570 fact468
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76)) :=
  propLogic184 _ _ _ _ _ fact450 Shared03.fact408 fact470 Shared03.fact455
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact569 fact471
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : Countable (TopologyByExample.OpenExtension (ℚ)) :=
  propLogic26 _ _ Shared03.fact777 («conditional_rule.open-extension-countable» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : Countable (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic26 _ _ fact473 («conditional_rule.open-extension-countable» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(TopologyByExample.TorsionHomeomorphismGroup ℚ) :=
    TopologyByExample.HomeoGroups.rat_not_torsion

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(TopologyByExample.AbelianHomeomorphismGroup ℚ) :=
  propLogic12 _ _ _ Shared03.fact1049 fact475 (fun _ _ ↦
    «conditional_rule.bihomogeneous-abelian-homeo-implies-torsion-homeo» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : ¬(TopologyByExample.AbelianHomeomorphismGroup
    (TopologyByExample.OpenExtension (ℚ))) :=
  propLogic23 _ _ fact476 («conditional_rule.open-extension-abelian-homeo» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : ¬(TopologyByExample.AbelianHomeomorphismGroup
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic23 _ _ fact477 («conditional_rule.open-extension-abelian-homeo» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(Subsingleton (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic1 _ _ fact478 (fun _ ↦
    «conditional_rule.subsingleton-implies-abelian-homeomorphism-group» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic12 _ _ _ fact474 fact479 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))) :=
  propLogic187 _ _ _ _ _ fact450 Shared03.fact408 fact480 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : ¬(TopologyByExample.ArcConnectedSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact449 fact481 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : ¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic23 _ _ Shared00.fact895 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76))) :=
  propLogic186 _ _ _ _ _ fact450 Shared03.fact408 fact483
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : ¬(LocallyConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact449 fact484
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76))) :=
  propLogic191 _ _ _ _ _ fact450 Shared03.fact408 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact449 fact486
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))) :=
  propLogic191 _ _ _ _ _ fact450 Shared03.fact408 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact449 fact488
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) :=
  propLogic62 _ _ Shared00.fact909 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition491 : Nontrivial (sp76) := by
  have h1015 : Nontrivial (sp76) := inferInstance
  exact h1015

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (sp76))) :=
  have _h1016 : Nontrivial (sp76) := condition491
  propLogic110 _ _ _ _ _ _ fact450 Shared03.fact408 fact467 Shared03.fact437 fact490
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ)))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))) :=
  propLogic1 _ _ fact492 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  have _h1019 : Nontrivial TopologyByExample.MixedRay := condition333
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact570 fact468 fact493
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact494 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact583
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact585
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact584
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact586
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact587
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact581
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(DiscreteTopology (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact571
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact562
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact563
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(TopologyByExample.CountablyMetacompactSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(CompactSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(ParacompactSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact449 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : T0Space ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact998 Shared02.fact665 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : T0Space (sp36) :=
  propLogic105 _ _ fact508 («conditional_rule.uniform-cone-t0» (X := ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : T1Space ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact993 Shared02.fact664 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : T1Space (sp36) :=
  propLogic105 _ _ fact510 («conditional_rule.uniform-cone-t1» (X := ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : T2Space ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact954 Shared02.fact663 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : T2Space (sp36) :=
  propLogic4 _ _ fact512 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : T25Space ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact1002 Shared02.fact677 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : T25Space (sp36) :=
  propLogic105 _ _ fact514 («conditional_rule.uniform-cone-urysohn» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Mysior)
    × (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact978 Shared02.fact666 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : TopologyByExample.FunctionallyHausdorffSpace (sp36) :=
  propLogic105 _ _ fact516 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : RegularSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact991 Shared02.fact670 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : RegularSpace (sp36) :=
  propLogic4 _ _ fact518 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition520 : Nonempty TopologyByExample.Mysior := by
  have h1073 : Nonempty TopologyByExample.Mysior := ⟨TopologyByExample.Mysior.infty⟩
  exact h1073

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : ¬(CompletelyRegularSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1074 : Nonempty TopologyByExample.Mysior := condition520
  have _h1075 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic100 _ _ _ Shared03.fact973 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic107 _ _ fact521 («conditional_rule.uniform-cone-completely-regular» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact523 : ¬(NormalSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1080 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact970 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : ¬(NormalSpace (sp36)) :=
  propLogic32 _ _ fact523 («conditional_rule.uniform-cone-normal-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(CompletelyNormalSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1085 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact971 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic32 _ _ fact525 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(PerfectlyNormalSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1090 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact964 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic13 _ _ fact527 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : TopologyByExample.PathPreconnectedSpace (sp36) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : PreconnectedSpace (sp36) :=
  propLogic3 _ _ fact529 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : TopologyByExample.ArcConnectedSpace (sp36) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : ¬(LocallyConnectedSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1101 : Nonempty TopologyByExample.Mysior := condition520
  have _h1102 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic100 _ _ _ Shared03.fact982 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(LocallyConnectedSpace (sp36)) :=
  propLogic32 _ _ fact532 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact534 : ¬(LocallyPathConnectedSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1107 : Nonempty TopologyByExample.Mysior := condition520
  have _h1108 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic100 _ _ _ Shared00.fact703 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(LocallyPathConnectedSpace (sp36)) :=
  propLogic32 _ _ fact534 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic0 _ _ fact535 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition537 : Nonempty ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)) := by
  have h1115 : Nonempty TopologyByExample.Mysior := condition520
  let : Nonempty TopologyByExample.Mysior := h1115
  have h1116 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  let : Nonempty TopologyByExample.NaturalsContinuumPower := h1116
  have h1114 : Nonempty ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))
    := inferInstance
  exact h1114

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  have _h1117 : Nonempty ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))
    := condition537
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := ((TopologyByExample.Mysior)
    × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic1 _ _ fact538 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  have _h1122 : Nonempty ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))
    := condition537
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact541 : ¬(Subsingleton (sp36)) :=
  propLogic1 _ _ fact538 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic48 _ _ _ fact529 fact541 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp36)))

private theorem fact543 : ¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1132 : Nonempty TopologyByExample.Mysior := condition520
  have _h1133 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic100 _ _ _ Shared00.fact687 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic32 _ _ fact543 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(DiscreteTopology (sp36)) :=
  propLogic0 _ _ fact544 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic9 _ _ _ fact530 fact545 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic1 _ _ fact546 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(ZeroDimensionalSpace (sp36)) :=
  have _h1141 : Nonempty ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))
    := condition537
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  have _h1144 : Nonempty ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))
    := condition537
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))

private theorem fact550 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1148 : Nonempty TopologyByExample.Mysior := condition520
  have _h1149 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic100 _ _ _ Shared00.fact688 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic32 _ _ fact550 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1154 : Nonempty TopologyByExample.Mysior := condition520
  propLogic28 _ _ Shared02.fact659 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(TopologyByExample.CountablyMetacompactSpace (sp36)) :=
  propLogic107 _ _ fact552 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(CompactSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1159 : Nonempty TopologyByExample.Mysior := condition520
  have _h1160 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic100 _ _ _ Shared03.fact961 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : ¬(CompactSpace (sp36)) :=
  propLogic32 _ _ fact554 («conditional_rule.uniform-cone-compact-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(ParacompactSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h1165 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact987 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(ParacompactSpace (sp36)) :=
  propLogic13 _ _ fact556 («conditional_rule.uniform-cone-paracompact» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : ¬(T0Space (sp27)) :=
  propLogic47 _ _ fact348 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : ¬(T1Space (sp27)) :=
  propLogic1 _ _ fact558 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(T2Space (sp27)) :=
  propLogic1 _ _ fact559 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : ¬(T25Space (sp27)) :=
  propLogic1 _ _ fact560 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic0 _ _ fact561 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : RegularSpace (sp27) :=
  propLogic45 _ _ _ fact348 fact116 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : CompletelyRegularSpace (sp27) :=
  propLogic43 _ _ _ fact348 fact118 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(NormalSpace (sp27)) :=
  propLogic46 _ _ _ fact348 fact358 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic44 _ _ _ fact348 fact360 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic46 _ _ _ fact348 fact362 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : PreconnectedSpace (sp27) :=
  propLogic43 _ _ _ fact348 fact139 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : TopologyByExample.PathPreconnectedSpace (sp27) :=
  propLogic45 _ _ _ fact348 fact132 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : TopologyByExample.ArcConnectedSpace (sp53) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : TopologyByExample.ArcConnectedSpace (sp27) :=
  propLogic43 _ _ _ fact348 fact570 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(LocallyConnectedSpace (sp27)) :=
  propLogic46 _ _ _ fact348 fact365 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic46 _ _ _ fact348 fact367
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic47 _ _ fact348 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  propLogic24 _ _ fact348 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic1 _ _ fact575 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic47 _ _ fact348 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic47 _ _ fact348 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic0 _ _ fact578 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic1 _ _ fact579 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic47 _ _ fact348 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic0 _ _ fact558 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(WeaklyLocallyCompactSpace (sp27)) :=
  propLogic46 _ _ _ fact348 fact378
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : ¬(DiscreteTopology (sp27)) :=
  propLogic0 _ _ fact583 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic0 _ _ fact567 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic0 _ _ fact585 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(TopologyByExample.CountablyMetacompactSpace (sp27)) :=
  propLogic44 _ _ _ fact348 fact383
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : ¬(CompactSpace (sp27)) :=
  propLogic44 _ _ _ fact348 fact385 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(ParacompactSpace (sp27)) :=
  propLogic46 _ _ _ fact348 fact387 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact367 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact133 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h1237 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  have _h1240 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic32 _ _ Shared02.fact653
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

private theorem fact595 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic47 _ _ Shared02.fact892 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(T0Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact596 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic1 _ _ fact596 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : ¬(T1Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact598 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X :=
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  propLogic45 _ _ _ Shared02.fact892 fact600
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic46 _ _ _ Shared02.fact892 Shared02.fact902
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

private theorem fact603 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic39 _ _ _ fact601 fact602 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(T2Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact603 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

private theorem fact605 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic1 _ _ fact603 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(T25Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact605 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

private theorem fact607 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))) :=
  propLogic0 _ _ fact605 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact595 fact607
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(RegularSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact602 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

private theorem fact610 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic44 _ _ _ Shared02.fact892 Shared02.fact890
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact595 fact610
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

private theorem fact612 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  propLogic45 _ _ _ Shared02.fact892 Shared02.fact899
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : NormalSpace (sp6) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact595 Shared03.fact578 fact612
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

private theorem fact614 : CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  propLogic43 _ _ _ Shared02.fact892 Shared02.fact888
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : CompletelyNormalSpace (sp6) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact595 Shared03.fact564 fact614
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic46 _ _ _ Shared02.fact892 Shared02.fact901
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact616
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  propLogic43 _ _ _ Shared02.fact892 Shared02.fact891
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : PreconnectedSpace (sp6) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact595 Shared03.fact570 fact618
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  propLogic45 _ _ _ Shared02.fact892 Shared02.fact900
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : TopologyByExample.PathPreconnectedSpace (sp6) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact595 Shared03.fact569 fact620
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  propLogic43 _ _ _ Shared02.fact892 Shared02.fact882
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : TopologyByExample.ArcConnectedSpace (sp6) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact595 Shared03.fact555 fact622
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : ¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic46 _ _ _ Shared02.fact892 Shared02.fact895
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(LocallyConnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact624
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic46 _ _ _ Shared02.fact892 Shared02.fact898
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact626
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

private theorem fact628 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))) :=
  propLogic47 _ _ Shared02.fact892
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact628
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))) :=
  propLogic24 _ _ Shared02.fact892 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))) :=
  propLogic1 _ _ fact630 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  have _h1319 : Nontrivial TopologyByExample.MixedRay := condition333
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact595 Shared03.fact570 fact618 fact631
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic1 _ _ fact632 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp6)))

private theorem fact634 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))) :=
  propLogic47 _ _ Shared02.fact892
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact634
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))) :=
  propLogic47 _ _ Shared02.fact892
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact636
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic0 _ _ fact636 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact638
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic1 _ _ fact603 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact640
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic47 _ _ Shared02.fact892 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ)
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact642
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))) :=
  propLogic0 _ _ fact596 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact644 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))
    :=
  propLogic0 _ _ fact624 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(DiscreteTopology (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact595 fact646 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))) :=
  propLogic0 _ _ fact602 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact595 fact648 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))) :=
  propLogic0 _ _ fact648 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact595 fact650
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : ¬(TopologyByExample.CountablyMetacompactSpace (sp6)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact595 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : ¬(CompactSpace (sp6)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact595 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : ¬(ParacompactSpace (sp6)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact595 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76)) :=
  propLogic184 _ _ _ _ _ Shared01.fact715 Shared03.fact408 Shared01.fact728 Shared03.fact941
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : T0Space (sp3) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact565 fact656
    («conditional_rule.wedge-t0» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : ¬(T1Space (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact560 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(T2Space (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact561 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(T25Space (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact572
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact573
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : ¬(RegularSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76)) :=
  propLogic184 _ _ _ _ _ Shared01.fact715 Shared03.fact408 Shared01.fact723 Shared03.fact468
    («conditional_rule.wedge-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : NormalSpace (sp3) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact578 fact664
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76)) :=
  propLogic185 _ _ _ _ _ Shared01.fact715 Shared03.fact408 Shared01.fact713 Shared03.fact429
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : CompletelyNormalSpace (sp3) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact564 fact666
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76)) :=
  propLogic185 _ _ _ _ _ Shared01.fact715 Shared03.fact408 Shared01.fact714 Shared03.fact437
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : PreconnectedSpace (sp3) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact570 fact669
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76)) :=
  propLogic184 _ _ _ _ _ Shared01.fact715 Shared03.fact408 Shared01.fact724 Shared03.fact455
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact569 fact671
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76)) :=
  propLogic185 _ _ _ _ _ Shared01.fact715 Shared03.fact408 Shared01.fact708 Shared03.fact454
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : TopologyByExample.ArcConnectedSpace (sp3) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact555 fact673
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76))) :=
  propLogic186 _ _ _ _ _ Shared01.fact715 Shared03.fact408 Shared01.fact722
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(LocallyConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact655 fact675
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76))) :=
  propLogic191 _ _ _ _ _ Shared01.fact715 Shared03.fact408 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact655 fact677
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

private theorem fact679 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))) :=
  propLogic191 _ _ _ _ _ Shared01.fact715 Shared03.fact408 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact655 fact679
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (sp76))) :=
  have _h1420 : Nontrivial (sp76) := condition491
  propLogic110 _ _ _ _ _ _ Shared01.fact715 Shared03.fact408 Shared01.fact714 Shared03.fact437
    Shared01.fact721 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))) :=
  propLogic1 _ _ fact681 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  have _h1423 : Nontrivial TopologyByExample.MixedRay := condition333
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact570 fact669 fact682
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact683 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact583
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact585
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact584
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact586
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact587
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact581
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : ¬(DiscreteTopology (sp3)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact571
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact562
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact563
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : ¬(TopologyByExample.CountablyMetacompactSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(CompactSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(ParacompactSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact655 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (sp76))))

private theorem fact697 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic25 _ («conditional_rule.indiscrete-tail-blowup-has-closed-point» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    ((sp76) × (WithTopology Bool ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X := ((sp76) × (WithTopology
    Bool ⊤))))

private theorem fact699 : ¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic47 _ _ fact698 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(T0Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact699 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic1 _ _ fact699 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(T1Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact701 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X := ((sp76) ×
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic45 _ _ _ fact698 fact703
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition705 : Nonempty (sp76) := by
  have h1472 : Nonempty (sp76) := inferInstance
  exact h1472

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition706 : Nonempty (WithTopology Bool ⊤) := by
  have h1475 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h1475
  have h1474 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h1475
    exact (inferInstance))
  exact h1474

private theorem condition707 : Nonempty ((sp76) × (WithTopology Bool ⊤)) := by
  have h1473 : Nonempty (sp76) := condition705
  let : Nonempty (sp76) := h1473
  have h1476 : Nonempty (WithTopology Bool ⊤) := condition706
  let : Nonempty (WithTopology Bool ⊤) := h1476
  have h1471 : Nonempty ((sp76) × (WithTopology Bool ⊤)) := inferInstance
  exact h1471

private theorem fact708 : ¬(RegularSpace (TopologyByExample.OpenExtension ((sp76) × (WithTopology
    Bool ⊤)))) :=
  have _h1477 : Nonempty ((sp76) × (WithTopology Bool ⊤)) := condition707
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := ((sp76) × (WithTopology Bool
    ⊤))))

private theorem fact709 : ¬(RegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic46 _ _ _ fact698 fact708 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

private theorem fact710 : ¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic39 _ _ _ fact704 fact709 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(T2Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact710 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact712 : ¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic1 _ _ fact710 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : ¬(T25Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact712 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact714 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic0 _ _ fact712 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact697 fact714
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : ¬(RegularSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact709 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact717 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤)))) :=
  have _h1495 : Nonempty ((sp76) × (WithTopology Bool ⊤)) := condition707
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := ((sp76) ×
    (WithTopology Bool ⊤))))

private theorem fact718 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic44 _ _ _ fact698 fact717 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact697 fact718
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact720 : NormalSpace (TopologyByExample.OpenExtension ((sp76) × (WithTopology
    Bool ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := ((sp76) × (WithTopology Bool ⊤))))

private theorem fact721 : NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic45 _ _ _ fact698 fact720 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : NormalSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact697 Shared03.fact578 fact721
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact723 : CompletelyNormalSpace ((sp76) × (WithTopology Bool ⊤)) :=
  have _h1509 : Nonempty (WithTopology Bool ⊤) := condition706
  propLogic43 _ _ _ Shared03.fact596 Shared03.fact429
    («conditional_rule.product-indiscrete-completely-normal» (X := (sp76)) (Y := (WithTopology Bool
    ⊤)))

private theorem fact724 : CompletelyNormalSpace (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))) :=
  propLogic14 _ _ fact723 («conditional_rule.open-extension-completely-normal» (X := ((sp76) ×
    (WithTopology Bool ⊤))))

private theorem fact725 : CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic43 _ _ _ fact698 fact724 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : CompletelyNormalSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact697 Shared03.fact564 fact725
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact727 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤)))) :=
  have _h1517 : Nonempty ((sp76) × (WithTopology Bool ⊤)) := condition707
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := ((sp76) ×
    (WithTopology Bool ⊤))))

private theorem fact728 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic46 _ _ _ fact698 fact727 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact728
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact730 : PreconnectedSpace (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := ((sp76) × (WithTopology Bool
    ⊤))))

private theorem fact731 : PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic43 _ _ _ fact698 fact730 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : PreconnectedSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact697 Shared03.fact570 fact731
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact733 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    ((sp76) × (WithTopology Bool ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := ((sp76) × (WithTopology
    Bool ⊤))))

private theorem fact734 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤)))) :=
  propLogic45 _ _ _ fact698 fact733 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact697 Shared03.fact569 fact734
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact736 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic24 _ _ fact698 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact697 fact736 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact738 : LocallyConnectedSpace ((sp76) × (WithTopology Bool ⊤)) :=
  propLogic5 _ _ _ Shared03.fact417 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (sp76)) (Y := (WithTopology Bool
    ⊤)))

private theorem fact739 : LocallyConnectedSpace (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))) :=
  propLogic14 _ _ fact738 («conditional_rule.open-extension-locally-connected» (X := ((sp76) ×
    (WithTopology Bool ⊤))))

private theorem fact740 : LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic45 _ _ _ fact698 fact739 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : LocallyConnectedSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact697 Shared03.fact577 fact740
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact742 : ¬(LocallyPathConnectedSpace ((sp76) × (WithTopology Bool ⊤))) :=
  have _h1549 : Nonempty (sp76) := condition705
  have _h1550 : Nonempty (WithTopology Bool ⊤) := condition706
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.product-locally-path-connected» (X :=
    (sp76)) (Y := (WithTopology Bool ⊤)))

private theorem fact743 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤)))) :=
  propLogic13 _ _ fact742 («conditional_rule.open-extension-locally-path-connected» (X := ((sp76) ×
    (WithTopology Bool ⊤))))

private theorem fact744 : ¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic46 _ _ _ fact698 fact743
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact744
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact746 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic47 _ _ fact698 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact746
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact748 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic24 _ _ fact698 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

private theorem fact749 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic1 _ _ fact748 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  have _h1564 : Nontrivial TopologyByExample.MixedRay := condition333
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact697 Shared03.fact570 fact731 fact749
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic1 _ _ fact750 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp5)))

private theorem fact752 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic47 _ _ fact698 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact752
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact754 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic47 _ _ fact698 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact754
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact756 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic0 _ _ fact754 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact756
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact758 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic1 _ _ fact710 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact758
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic47 _ _ fact698 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact760
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact762 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic0 _ _ fact699 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact762 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact764 : ¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic0 _ _ fact760 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(DiscreteTopology (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact697 fact764 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact766 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic0 _ _ fact709 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact697 fact766 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact768 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic8 _ _ _ fact740 fact744 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact697 fact768
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(TopologyByExample.CountablyMetacompactSpace (sp5)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact697 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(CompactSpace (sp5)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact697 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : ¬(ParacompactSpace (sp5)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact697 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact773 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

private theorem fact774 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic47 _ _ fact698 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : ¬(T0Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact774 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact776 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic1 _ _ fact774 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : ¬(T1Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact776 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact778 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic45 _ _ _ fact698 fact703
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

private theorem fact779 : ¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic46 _ _ _ fact698 fact708 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic39 _ _ _ fact778 fact779 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ¬(T2Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact780 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic1 _ _ fact780 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : ¬(T25Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact782 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic0 _ _ fact782 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact773 fact784
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : ¬(RegularSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact779 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact787 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic44 _ _ _ fact698 fact717 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : ¬(CompletelyRegularSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact773 fact787
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact789 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic45 _ _ _ fact698 fact720 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : NormalSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact773 Shared03.fact578 fact789
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact791 : CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic43 _ _ _ fact698 fact724 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : CompletelyNormalSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact773 Shared03.fact564 fact791
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact793 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic46 _ _ _ fact698 fact727 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact793
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact795 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic43 _ _ _ fact698 fact730 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : PreconnectedSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact773 Shared03.fact570 fact795
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact797 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤)))) :=
  propLogic45 _ _ _ fact698 fact733 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact773 Shared03.fact569 fact797
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact799 : TopologyByExample.ArcConnectedSpace ((sp76) × (WithTopology Bool ⊤)) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared03.fact454 Shared00.fact663
    («conditional_rule.product-arc-connected-ultraconnected» (X := (sp76)) (Y := (WithTopology Bool
    ⊤)))

private theorem fact800 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((sp76) × (WithTopology
    Bool ⊤))) :=
  have _h1668 : Nonempty (sp76) := condition705
  have _h1669 : Nonempty (WithTopology Bool ⊤) := condition706
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (sp76)) (Y := (WithTopology Bool ⊤)))

private theorem fact801 : TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    ((sp76) × (WithTopology Bool ⊤))) :=
  propLogic91 _ _ _ fact799 fact800
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X := ((sp76) × (WithTopology
    Bool ⊤))))

private theorem fact802 : TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤)))) :=
  propLogic43 _ _ _ fact698 fact801 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : TopologyByExample.ArcConnectedSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact773 Shared03.fact555 fact802
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))) :=
  propLogic45 _ _ _ fact698 fact739 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : LocallyConnectedSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact773 Shared03.fact577 fact804
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact806 : ¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic46 _ _ _ fact698 fact743
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact806
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact808 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic47 _ _ fact698 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact808
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact810 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic24 _ _ fact698 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

private theorem fact811 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic1 _ _ fact810 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  have _h1691 : Nontrivial TopologyByExample.MixedRay := condition333
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact773 Shared03.fact570 fact795 fact811
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact812 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

private theorem fact814 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic47 _ _ fact698 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact814
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact816 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic47 _ _ fact698 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact816
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact818 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic0 _ _ fact816 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact818
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact820 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic1 _ _ fact780 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact820
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

private theorem fact822 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic47 _ _ fact698 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact822
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic0 _ _ fact774 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact824 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact826 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))) :=
  propLogic0 _ _ fact822 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(DiscreteTopology (sp4)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact773 fact826 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic0 _ _ fact779 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact773 fact828 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((sp76) × (WithTopology Bool ⊤))))))

private theorem fact830 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))) :=
  propLogic8 _ _ _ fact804 fact806 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact773 fact830
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : ¬(TopologyByExample.CountablyMetacompactSpace (sp4)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact773 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(CompactSpace (sp4)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact773 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(ParacompactSpace (sp4)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact773 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((sp76) ×
    (WithTopology Bool ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (sp52) (sp76)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (sp52)) (Y := (sp76)))

private theorem fact836 : T0Space (TopologyByExample.ClosedPointWedge (sp52) (sp76)) :=
  propLogic184 _ _ _ _ _ Shared03.fact922 Shared03.fact408 Shared03.fact942 Shared03.fact941
    («conditional_rule.wedge-t0» (X := (sp52)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : T0Space (sp1) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact565 fact836
    («conditional_rule.wedge-t0» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : ¬(T1Space (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact560 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(T2Space (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact561 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.MixedRay)) (Y := (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(T25Space (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact572
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact573
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(RegularSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(CompletelyRegularSpace (sp1)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : NormalSpace (TopologyByExample.ClosedPointWedge (sp52) (sp76)) :=
  propLogic184 _ _ _ _ _ Shared03.fact922 Shared03.fact408 Shared03.fact928 Shared03.fact468
    («conditional_rule.wedge-normal» (X := (sp52)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : NormalSpace (sp1) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact578 fact844
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

private theorem fact846 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (sp52) (sp76))
    :=
  propLogic185 _ _ _ _ _ Shared03.fact922 Shared03.fact408 Shared03.fact915 Shared03.fact429
    («conditional_rule.wedge-completely-normal» (X := (sp52)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : CompletelyNormalSpace (sp1) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact564 fact846
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

private theorem fact849 : PreconnectedSpace (TopologyByExample.ClosedPointWedge (sp52) (sp76)) :=
  propLogic185 _ _ _ _ _ Shared03.fact922 Shared03.fact408 Shared03.fact917 Shared03.fact437
    («conditional_rule.wedge-connected» (X := (sp52)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : PreconnectedSpace (sp1) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact570 fact849
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

private theorem fact851 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (sp52) (sp76)) :=
  propLogic184 _ _ _ _ _ Shared03.fact922 Shared03.fact408 Shared03.fact930 Shared03.fact455
    («conditional_rule.wedge-path-connected» (X := (sp52)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact569 fact851
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

private theorem fact853 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (sp52) (sp76)) :=
  propLogic185 _ _ _ _ _ Shared03.fact922 Shared03.fact408 Shared03.fact911 Shared03.fact454
    («conditional_rule.wedge-arc-connected» (X := (sp52)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : TopologyByExample.ArcConnectedSpace (sp1) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact555 fact853
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

private theorem fact855 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (sp52) (sp76))
    :=
  propLogic184 _ _ _ _ _ Shared03.fact922 Shared03.fact408 Shared03.fact925 Shared03.fact417
    («conditional_rule.wedge-locally-connected» (X := (sp52)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : LocallyConnectedSpace (sp1) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact577 fact855
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

private theorem fact857 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (sp52)
    (sp76))) :=
  propLogic191 _ _ _ _ _ Shared03.fact922 Shared03.fact408 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (sp52)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact835 fact857
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

private theorem fact859 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))) :=
  propLogic191 _ _ _ _ _ Shared03.fact922 Shared03.fact408 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (sp52)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact835 fact859
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic62 _ _ Shared00.fact660 («conditional_rule.open-extension-dispersion-point» (X :=
    (sp76)))

private theorem fact862 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (sp52) (sp76))) :=
  have _h1794 : Nontrivial (sp76) := condition491
  propLogic110 _ _ _ _ _ _ Shared03.fact922 Shared03.fact408 Shared03.fact917 Shared03.fact437
    fact861 («conditional_rule.wedge-not-biconnected-left» (X := (sp52)) (Y := (sp76)))

private theorem fact863 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))) :=
  propLogic1 _ _ fact862 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  have _h1797 : Nontrivial TopologyByExample.MixedRay := condition333
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact570 fact849 fact863
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact864 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact583
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact585
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact584
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact586
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact587
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact581
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : ¬(DiscreteTopology (sp1)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact571
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact562
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact563
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : ¬(TopologyByExample.CountablyMetacompactSpace (sp1)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(CompactSpace (sp1)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(ParacompactSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact835 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp52) (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(T0Space (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact1228
    («conditional_rule.wedge-t0» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(T1Space (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact560
    («conditional_rule.wedge-t1» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(T2Space (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact561
    («conditional_rule.wedge-t2» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : ¬(T25Space (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact572
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact573
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : ¬(RegularSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : NormalSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact578 Shared03.fact1226
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : CompletelyNormalSpace (sp7) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact564 Shared03.fact1223
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : PreconnectedSpace (sp7) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact570 Shared03.fact1224
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : TopologyByExample.PathPreconnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact569 Shared03.fact1227
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : TopologyByExample.ArcConnectedSpace (sp7) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact555 Shared03.fact1222
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

private theorem fact891 : LocallyConnectedSpace (ℕ → (ℝ × WithTopology Bool ⊤)) :=
  propLogic244 _ _ _ Shared01.fact209 Shared01.fact184
    («conditional_rule.countable-power-locally-connected» (X := (ℝ × WithTopology Bool ⊤)))

private theorem fact892 : LocallyConnectedSpace (TopologyByExample.OpenExtension (ℕ → (ℝ ×
    WithTopology Bool ⊤))) :=
  propLogic26 _ _ fact891 («conditional_rule.open-extension-locally-connected» (X := (ℕ → (ℝ ×
    WithTopology Bool ⊤))))

private theorem fact893 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    :=
  propLogic113 _ _ _ _ _ Shared03.fact833 Shared03.fact413 fact892 Shared03.fact420
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ ×
    WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : LocallyConnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact577 fact893
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

private theorem fact895 : LocallyPathConnectedSpace (ℕ → (ℝ × WithTopology Bool ⊤)) :=
  propLogic34 _ _ _ Shared01.fact210 Shared01.fact223
    («conditional_rule.countable-power-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)))

private theorem fact896 : LocallyPathConnectedSpace (TopologyByExample.OpenExtension (ℕ → (ℝ ×
    WithTopology Bool ⊤))) :=
  propLogic26 _ _ fact895 («conditional_rule.open-extension-locally-path-connected» (X := (ℕ → (ℝ ×
    WithTopology Bool ⊤))))

private theorem fact897 : LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    :=
  propLogic113 _ _ _ _ _ Shared03.fact833 Shared03.fact413 fact896 Shared03.fact419
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ
    × WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : LocallyPathConnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact576 fact897
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

private theorem fact899 : TopologyByExample.LocallyArcConnectedSpace (ℕ → (ℝ × WithTopology Bool
    ⊤)) :=
  propLogic101 _ _ _ Shared03.fact812 Shared01.fact205
    («conditional_rule.countable-power-arc-connected-locally-arc-connected» (X := (ℝ × WithTopology
    Bool ⊤)))

private theorem fact900 : TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) :=
  propLogic58 _ _ _ fact899 Shared03.fact817
    («conditional_rule.open-extension-locally-arc-connected» (X := (ℕ → (ℝ × WithTopology Bool
    ⊤))))

private theorem fact901 : TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) :=
  propLogic113 _ _ _ _ _ Shared03.fact833 Shared03.fact413 fact900 Shared03.fact418
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ
    × WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : TopologyByExample.LocallyArcConnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact575 fact901
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

private theorem fact903 : ¬(TotallyDisconnectedSpace (ℕ → (ℝ × WithTopology Bool ⊤))) :=
  propLogic23 _ _ Shared01.fact231 («conditional_rule.countable-power-totally-disconnected» (X :=
    (ℝ × WithTopology Bool ⊤)))

private theorem fact904 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (ℕ → (ℝ × WithTopology Bool ⊤)))) :=
  propLogic62 _ _ fact903 («conditional_rule.open-extension-dispersion-point» (X := (ℕ → (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition905 : Nontrivial TopologyByExample.LongLine := by
  have h1882 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h1882

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) :=
  have _h1883 : Nontrivial TopologyByExample.LongLine := condition905
  propLogic110 _ _ _ _ _ _ Shared03.fact833 Shared03.fact413 Shared03.fact832 Shared03.fact439
    fact904 («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.OpenExtension
    (ℕ → (ℝ × WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))) :=
  propLogic1 _ _ fact906 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  have _h1886 : Nontrivial TopologyByExample.MixedRay := condition333
  propLogic110 _ _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact570 Shared03.fact1224
    fact907 («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact908 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact583
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact585
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact584
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact586
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact587
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact581
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(DiscreteTopology (sp7)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact571
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact562
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact563
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(TopologyByExample.CountablyMetacompactSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : ¬(CompactSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(ParacompactSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 Shared03.fact1225 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.MixedRay) :=
  propLogic38 _ _ _ Shared03.fact575 Shared03.fact571 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.MixedRay) :=
  propLogic103 _ _ _ _ _ Shared03.fact565 Shared03.fact578 Shared03.fact577 Shared03.fact556 (fun _
    _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-countably-metacompact»
    (X := (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(TopologyByExample.ArcConnectedSpace (sp75)) :=
  propLogic12 _ _ _ Shared03.fact588 Shared03.fact651 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : ¬(TopologyByExample.BiconnectedSpace (sp75)) :=
  propLogic167 _ _ _ Shared03.fact607 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (Topology.WithUpper ℕᵒᵈ))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic1 _ _ fact925 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : T0Space (sp11) :=
  propLogic72 _ _ _ _ _ fact65 fact155 Shared02.fact665 fact204 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : T1Space (sp11) :=
  propLogic72 _ _ _ _ _ fact65 fact155 Shared02.fact664 fact206 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : T2Space (sp11) :=
  propLogic72 _ _ _ _ _ fact65 fact155 Shared02.fact663 fact208 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : T25Space (sp11) :=
  propLogic72 _ _ _ _ _ fact65 fact155 Shared02.fact677 fact210 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : TopologyByExample.FunctionallyHausdorffSpace (sp11) :=
  propLogic70 _ _ _ _ _ fact65 fact155 Shared02.fact666 fact212
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : RegularSpace (sp11) :=
  propLogic72 _ _ _ _ _ fact65 fact155 Shared02.fact670 fact161 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : CompletelyRegularSpace (sp11) :=
  propLogic70 _ _ _ _ _ fact65 fact155 Shared02.fact658 fact163
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.NaturalsContinuumPower))
    (Y := (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(NormalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ fact65 fact155 Shared02.fact655 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(CompletelyNormalSpace (sp11)) :=
  propLogic114 _ _ _ _ _ fact65 fact155 Shared02.fact656
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.NaturalsContinuumPower))
    (Y := (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ fact65 fact155 Shared02.fact669 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(PreconnectedSpace (sp11)) :=
  propLogic114 _ _ _ _ _ fact65 fact155 fact78 («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : ¬(TopologyByExample.PathPreconnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ fact65 fact155 fact80 («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic114 _ _ _ _ _ fact65 fact155 fact82 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : ¬(LocallyConnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ fact65 fact155 fact85 («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ fact65 fact155 fact87 («conditional_rule.wedge-locally-path-connected» (X
    := (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ fact65 fact155 fact129 («conditional_rule.wedge-locally-arc-connected» (X
    := (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  propLogic0 _ _ fact937 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact943 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.NaturalsContinuumPower) :=
  propLogic1 _ _ fact229 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ fact65 fact155 fact945 («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : TopologyByExample.TotallyPathDisconnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ fact65 fact155 Shared02.fact676 fact173
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic74 _ _ _ _ _ fact65 fact155 fact234 («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic74 _ _ _ _ _ fact65 fact155 fact236 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic74 _ _ _ _ _ fact65 fact155 fact239 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic73 _ _ _ _ _ fact65 fact155 Shared02.fact673 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : ¬(DiscreteTopology (sp11)) :=
  propLogic114 _ _ _ _ _ fact65 fact155 Shared02.fact662 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic73 _ _ _ _ _ fact65 fact155 Shared02.fact652 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic114 _ _ _ _ _ fact65 fact155 Shared02.fact653
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(TopologyByExample.CountablyMetacompactSpace (sp11)) :=
  propLogic114 _ _ _ _ _ fact65 fact155 Shared02.fact659
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ¬(CompactSpace (sp11)) :=
  propLogic114 _ _ _ _ _ fact65 fact155 fact103 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ¬(ParacompactSpace (sp11)) :=
  propLogic73 _ _ _ _ _ fact65 fact155 Shared02.fact668 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.NaturalsContinuumPower)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : T0Space (sp59) :=
  propLogic138 _ _ _ fact1 Shared03.fact1132 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : T0Space (sp39) :=
  propLogic105 _ _ fact958 («conditional_rule.pathless-cone-t0» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : T1Space (sp59) :=
  propLogic138 _ _ _ fact4 Shared03.fact1133 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : T1Space (sp39) :=
  propLogic105 _ _ fact960 («conditional_rule.pathless-cone-t1» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : T2Space (sp59) :=
  propLogic138 _ _ _ fact3 Shared03.fact1112 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : T2Space (sp39) :=
  propLogic4 _ _ fact962 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(T25Space (sp59)) :=
  propLogic100 _ _ _ fact7 («conditional_rule.sum-urysohn» (X := (TopologyByExample.MisraE0)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(T25Space (sp39)) :=
  propLogic107 _ _ fact964 («conditional_rule.pathless-cone-urysohn» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  propLogic100 _ _ _ fact11 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  propLogic107 _ _ fact966 («conditional_rule.pathless-cone-functionally-hausdorff» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : ¬(RegularSpace (sp59)) :=
  propLogic100 _ _ _ fact13 («conditional_rule.sum-regular» (X := (TopologyByExample.MisraE0)) (Y
    := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : ¬(RegularSpace (sp39)) :=
  propLogic107 _ _ fact968 («conditional_rule.pathless-cone-regular» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(CompletelyRegularSpace (sp59)) :=
  propLogic100 _ _ _ fact15 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic32 _ _ fact970 («conditional_rule.pathless-cone-completely-regular-reflection» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : ¬(TopologyByExample.CountablyParacompactSpace (sp59)) :=
  propLogic100 _ _ _ fact19 («conditional_rule.sum-countably-paracompact» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(NormalSpace (sp39)) :=
  propLogic32 _ _ fact972 («conditional_rule.pathless-cone-normal-reflection» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : ¬(CompletelyNormalSpace (sp59)) :=
  propLogic100 _ _ _ fact22 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic32 _ _ fact974 («conditional_rule.pathless-cone-completely-normal-reflection» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : ¬(PerfectlyNormalSpace (sp59)) :=
  propLogic100 _ _ _ fact24 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic32 _ _ fact976 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : PreconnectedSpace (sp39) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.MisraE0
    :=
  propLogic4 _ _ fact34 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : TopologyByExample.TotallyPathDisconnectedSpace (sp59) :=
  propLogic138 _ _ _ fact979 Shared03.fact1134 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : TopologyByExample.TotallyPathDisconnectedSpace (sp39) :=
  propLogic4 _ _ fact980 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X := (sp59)))

private theorem condition982 : Nonempty (sp59) := by
  have h2038 : Nonempty TopologyByExample.MisraE0 := condition8
  let : Nonempty TopologyByExample.MisraE0 := h2038
  have h2037 : Nonempty (sp59) := inferInstance
  exact h2037

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  have _h2039 : Nonempty (sp59) := condition982
  propLogic24 _ _ fact962 («conditional_rule.pathless-cone-not-biconnected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : ¬(Subsingleton (sp39)) :=
  propLogic1 _ _ fact983 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  propLogic2 _ _ _ fact981 fact984 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact985 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : ¬(LocallyConnectedSpace (sp59)) :=
  propLogic100 _ _ _ fact37 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : ¬(LocallyConnectedSpace (sp39)) :=
  propLogic32 _ _ fact987 («conditional_rule.pathless-cone-locally-connected-reflection» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic1 _ _ fact988 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact989 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact983 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(TopologyByExample.PseudocompactSpace (sp59)) :=
  propLogic100 _ _ _ fact27 («conditional_rule.sum-pseudocompact» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(TopologyByExample.PseudocompactSpace (sp39)) :=
  propLogic32 _ _ fact992 («conditional_rule.pathless-cone-pseudocompact-reflection» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  propLogic1 _ _ fact993 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(CompactSpace (sp59)) :=
  propLogic100 _ _ _ fact60 («conditional_rule.sum-compact» (X := (TopologyByExample.MisraE0)) (Y
    := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(WeaklyLocallyCompactSpace (sp39)) :=
  propLogic32 _ _ fact995 («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : ¬(DiscreteTopology (sp39)) :=
  propLogic0 _ _ fact996 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic9 _ _ _ fact978 fact997 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic0 _ _ fact965 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic1 _ _ fact971 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic8 _ _ _ fact961 fact998 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic0 _ _ fact969 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic0 _ _ fact1002 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp39)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard09
