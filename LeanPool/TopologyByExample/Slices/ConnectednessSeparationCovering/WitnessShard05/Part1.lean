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
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.Gao
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinNiemytzki
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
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
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
import LeanPool.TopologyByExample.Spaces.RealLine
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

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard05

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := (TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := (TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := (TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := (TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := (TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := (TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := (TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := (TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := (TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := (TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology
    Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (TopologyByExample.HewittCondensedRudinArc) × (WithTopology
    Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := (WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := (TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp76 := TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp77 := (TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp78 := (ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp79 := (TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp80 := (TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp81 := (TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp82 := (CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp83 := (TopologyByExample.Gao.Space) ⊕ (ℚ)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T0Space (sp83) :=
  propLogic138 _ _ _ Shared02.fact317 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : ¬(T1Space (sp83)) :=
  propLogic100 _ _ _ Shared02.fact318 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : ¬(T2Space (sp83)) :=
  propLogic100 _ _ _ Shared02.fact308 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : ¬(T25Space (sp83)) :=
  propLogic100 _ _ _ Shared02.fact322 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact304 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(RegularSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact315 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(CompletelyRegularSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact296 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : NormalSpace (sp83) :=
  propLogic138 _ _ _ Shared02.fact310 Shared03.fact779 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(CompletelyNormalSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact293 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(PerfectlyNormalSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact312 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

private theorem condition10 : Nonempty TopologyByExample.Gao.Space := by
  have h22 : Nonempty TopologyByExample.Gao.Space := inferInstance
  exact h22

private theorem condition11 : Nonempty ℚ := by
  have h24 : Nonempty ℚ := inferInstance
  exact h24

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(PreconnectedSpace (sp83)) :=
  have _h23 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h25 : Nonempty ℚ := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Gao.Space)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(TopologyByExample.PathPreconnectedSpace (sp83)) :=
  have _h28 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h29 : Nonempty ℚ := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Gao.Space)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(TopologyByExample.ArcConnectedSpace (sp83)) :=
  propLogic0 _ _ fact13 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp83)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(LocallyConnectedSpace (sp83)) :=
  propLogic97 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(LocallyPathConnectedSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact290 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact305 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(TopologyByExample.BiconnectedSpace (sp83)) :=
  propLogic0 _ _ fact12 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp83)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(TopologyByExample.HasDispersionPoint (sp83)) :=
  propLogic1 _ _ fact18 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp83)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(TopologyByExample.StronglyConnectedSpace (sp83)) :=
  have _h44 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h45 : Nonempty ℚ := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Gao.Space))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact320 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TotallyDisconnectedSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact319 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(TotallySeparatedSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact321 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(ZeroDimensionalSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact323 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(TopologyByExample.ScatteredSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact316 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(DiscreteTopology (sp83)) :=
  propLogic100 _ _ _ Shared02.fact302 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologicalSpace.MetrizableSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact309 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact291 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(TopologyByExample.CountablyMetacompactSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact284 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(CompactSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact287 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(ParacompactSpace (sp83)) :=
  propLogic100 _ _ _ Shared02.fact311 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : T0Space (sp47) :=
  propLogic137 _ _ _ Shared01.fact931 Shared02.fact330 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : T1Space (sp47) :=
  propLogic137 _ _ _ Shared01.fact920 Shared02.fact329 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : T2Space (sp47) :=
  propLogic137 _ _ _ Shared01.fact919 Shared02.fact356 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : T25Space (sp47) :=
  propLogic137 _ _ _ Shared01.fact918 Shared02.fact355 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact332 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(RegularSpace (sp47)) :=
  propLogic68 _ _ _ Shared01.fact905 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(CompletelyRegularSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact333 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(NormalSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact341 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact342 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact352 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

private theorem condition42 : Nonempty TopologyByExample.RadialPlane := by
  have h90 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h90

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition43 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := by
  have h92 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := inferInstance
  exact h92

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(PreconnectedSpace (sp47)) :=
  have _h91 : Nonempty TopologyByExample.RadialPlane := condition42
  have _h93 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(TopologyByExample.PathPreconnectedSpace (sp47)) :=
  have _h96 : Nonempty TopologyByExample.RadialPlane := condition42
  have _h97 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.RadialPlane))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(TopologyByExample.ArcConnectedSpace (sp47)) :=
  propLogic0 _ _ fact45 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : LocallyConnectedSpace (sp47) :=
  propLogic137 _ _ _ Shared01.fact926 Shared02.fact336 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact338 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact348 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  propLogic0 _ _ fact44 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic68 _ _ _ Shared01.fact933 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic12 _ _ _ fact33 fact51 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  have _h114 : Nonempty TopologyByExample.RadialPlane := condition42
  have _h115 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact353 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact357 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact358 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact354 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(DiscreteTopology (sp47)) :=
  propLogic93 _ _ _ Shared02.fact344 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact350 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact339 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : ¬(TopologyByExample.CountablyMetacompactSpace (sp47)) :=
  propLogic68 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : ¬(CompactSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact335 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : ¬(ParacompactSpace (sp47)) :=
  propLogic93 _ _ _ Shared02.fact351 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : ¬(T0Space (sp81)) :=
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(T1Space (sp81)) :=
  propLogic100 _ _ _ Shared02.fact318 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : ¬(T2Space (sp81)) :=
  propLogic100 _ _ _ Shared02.fact308 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : ¬(T25Space (sp81)) :=
  propLogic100 _ _ _ Shared02.fact322 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact304 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(RegularSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact315 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(CompletelyRegularSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact296 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : NormalSpace (sp81) :=
  propLogic138 _ _ _ Shared02.fact310 Shared02.fact1147 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(CompletelyNormalSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact293 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : ¬(PerfectlyNormalSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact312 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

private theorem condition74 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h160 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h160
  have h159 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h160
    exact (inferInstance))
  exact h159

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(PreconnectedSpace (sp81)) :=
  have _h158 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h161 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Gao.Space)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : ¬(TopologyByExample.PathPreconnectedSpace (sp81)) :=
  have _h164 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h165 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Gao.Space)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : ¬(TopologyByExample.ArcConnectedSpace (sp81)) :=
  propLogic0 _ _ fact76 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp81)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : LocallyConnectedSpace (sp81) :=
  propLogic138 _ _ _ Shared02.fact289 Shared02.fact1143 («conditional_rule.sum-locally-connected»
    (X := (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(LocallyPathConnectedSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact290 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact305 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(TopologyByExample.BiconnectedSpace (sp81)) :=
  propLogic0 _ _ fact75 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp81)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(TopologyByExample.HasDispersionPoint (sp81)) :=
  propLogic8 _ _ _ fact78 fact76 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp81)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.StronglyConnectedSpace (sp81)) :=
  have _h180 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h181 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Gao.Space))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact320 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TotallyDisconnectedSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact319 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(TotallySeparatedSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact321 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(ZeroDimensionalSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact323 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(TopologyByExample.ScatteredSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact316 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(DiscreteTopology (sp81)) :=
  propLogic100 _ _ _ Shared02.fact302 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(TopologicalSpace.MetrizableSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact309 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact291 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(TopologyByExample.CountablyMetacompactSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact284 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(CompactSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact287 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : ¬(ParacompactSpace (sp81)) :=
  propLogic100 _ _ _ Shared02.fact311 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : T0Space (sp22) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact931 Shared02.fact330
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : T1Space (sp22) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact920 Shared02.fact329
    («conditional_rule.wedge-t1» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : T2Space (sp22) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact919 Shared02.fact356
    («conditional_rule.wedge-t2» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : T25Space (sp22) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact918 Shared02.fact355
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact332
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : ¬(RegularSpace (sp22)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact905
    («conditional_rule.wedge-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact333
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(NormalSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact341
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact342
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact352
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : PreconnectedSpace (sp22) :=
  propLogic109 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact912 Shared02.fact337
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(TopologyByExample.PathPreconnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact326
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : ¬(TopologyByExample.ArcConnectedSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact327
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : LocallyConnectedSpace (sp22) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact926 Shared02.fact336
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact338
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact348
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition111 : Nontrivial TopologyByExample.HewittBernsteinTPD.Space := by
  have h238 : Nontrivial TopologyByExample.HewittBernsteinTPD.Space := inferInstance
  exact h238

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  have _h239 : Nontrivial TopologyByExample.HewittBernsteinTPD.Space := condition111
  propLogic110 _ _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact912 Shared02.fact337
    Shared01.fact923 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact112 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact899
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact933
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RadialPlane)) (Y
    := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact353
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact357
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact358
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact354
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(DiscreteTopology (sp22)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact344
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact350
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact339
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(TopologyByExample.CountablyMetacompactSpace (sp22)) :=
  propLogic111 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(CompactSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact335
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(ParacompactSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared02.fact346 Shared02.fact351
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : T0Space (sp72) :=
  propLogic5 _ _ _ Shared02.fact317 Shared01.fact931 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(T1Space (sp72)) :=
  have _h270 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h271 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact318 («conditional_rule.product-t1» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(T2Space (sp72)) :=
  have _h274 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h275 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact308 («conditional_rule.product-t2» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : ¬(T25Space (sp72)) :=
  have _h278 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h279 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact322 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp72)) :=
  have _h282 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h283 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact304 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(RegularSpace (sp72)) :=
  have _h286 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h287 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact315 («conditional_rule.product-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(CompletelyRegularSpace (sp72)) :=
  have _h290 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h291 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact296 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(NormalSpace (sp72)) :=
  have _h294 : Nonempty TopologyByExample.Gao.Space := condition10
  propLogic28 _ _ Shared01.fact909 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(CompletelyNormalSpace (sp72)) :=
  have _h297 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic28 _ _ Shared02.fact293 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(PerfectlyNormalSpace (sp72)) :=
  have _h300 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic28 _ _ Shared02.fact312 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : PreconnectedSpace (sp72) :=
  propLogic5 _ _ _ Shared02.fact299 Shared01.fact912 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : TopologyByExample.PathPreconnectedSpace (sp72) :=
  propLogic5 _ _ _ Shared02.fact298 Shared01.fact897 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : TopologyByExample.ArcConnectedSpace (sp72) :=
  propLogic130 _ _ _ _ Shared02.fact297 Shared01.fact896 Shared01.fact933
    («conditional_rule.product-ultraconnected-arc-connected» (X := (TopologyByExample.Gao.Space))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : LocallyConnectedSpace (sp72) :=
  propLogic5 _ _ _ Shared02.fact289 Shared01.fact926 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : ¬(LocallyPathConnectedSpace (sp72)) :=
  have _h311 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h312 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact290 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact140 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic167 _ _ _ Shared02.fact303 Shared01.fact930
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic1 _ _ fact142 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  have _h321 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h322 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic97 _ _ _ Shared01.fact899 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp72)) :=
  have _h325 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h326 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact320 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(TotallyDisconnectedSpace (sp72)) :=
  have _h329 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h330 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact319 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(TotallySeparatedSpace (sp72)) :=
  have _h333 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h334 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact321 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(ZeroDimensionalSpace (sp72)) :=
  have _h337 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h338 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact323 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  have _h341 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h342 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact316 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(DiscreteTopology (sp72)) :=
  have _h345 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic28 _ _ Shared02.fact302 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  have _h348 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h349 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact309 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  have _h352 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h353 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact291 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(TopologyByExample.CountablyMetacompactSpace (sp72)) :=
  have _h356 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic28 _ _ Shared02.fact284 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(CompactSpace (sp72)) :=
  have _h359 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h360 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic100 _ _ _ Shared02.fact287 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(ParacompactSpace (sp72)) :=
  have _h363 : Nonempty TopologyByExample.RadialPlane := condition42
  propLogic28 _ _ Shared02.fact311 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : T0Space (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact931 Shared03.fact219
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : T1Space (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact920 Shared03.fact209
    («conditional_rule.wedge-t1» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : T2Space (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact919 Shared03.fact187
    («conditional_rule.wedge-t2» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : T25Space (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact918 Shared03.fact223
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact208
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(RegularSpace (sp19)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact905
    («conditional_rule.wedge-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact194
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(NormalSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact201
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact202
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact217
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : PreconnectedSpace (sp19) :=
  propLogic109 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact912 Shared03.fact203
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : TopologyByExample.PathPreconnectedSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact897 Shared03.fact188
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : TopologyByExample.ArcConnectedSpace (sp19) :=
  propLogic109 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact896 Shared03.fact189
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : LocallyConnectedSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact926 Shared03.fact197
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition172 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := by
  have h398 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := inferInstance
  exact h398

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  have _h399 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := condition172
  propLogic110 _ _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact912 Shared03.fact203
    Shared01.fact923 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact173 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact899
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact220
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RadialPlane)) (Y
    := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact221
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact222
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact205
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact218
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(DiscreteTopology (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact206
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact215
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact198
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(TopologyByExample.CountablyMetacompactSpace (sp19)) :=
  propLogic111 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(CompactSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact196
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(ParacompactSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact211 Shared03.fact216
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80))) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (sp80)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic47 _ _ fact188 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : ¬(T0Space (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact189 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic1 _ _ fact189 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(T1Space (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact191 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension (sp80)) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80))) :=
  propLogic45 _ _ _ fact188 fact193
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension (sp80))))

private theorem condition195 : Nonempty (sp80) := by
  have h448 : Nonempty TopologyByExample.Gao.Space := condition10
  let : Nonempty TopologyByExample.Gao.Space := h448
  have h449 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  let : Nonempty (WithTopology (ℝ) ⊤) := h449
  have h447 : Nonempty (sp80) := inferInstance
  exact h447

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(RegularSpace (TopologyByExample.OpenExtension (sp80))) :=
  have _h450 : Nonempty (sp80) := condition195
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : ¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic46 _ _ _ fact188 fact196 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic39 _ _ _ fact194 fact197 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : ¬(T2Space (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact198 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))))

private theorem fact200 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic1 _ _ fact198 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(T25Space (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact200 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic0 _ _ fact200 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact187 fact202
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(RegularSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact197 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (sp80))) :=
  have _h468 : Nonempty (sp80) := condition195
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic44 _ _ _ fact188 fact205 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact187 fact206
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : NormalSpace (TopologyByExample.OpenExtension (sp80)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80))) :=
  propLogic45 _ _ _ fact188 fact208 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : NormalSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact187 Shared01.fact387 fact209
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(CompletelyNormalSpace (sp80)) :=
  have _h482 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic28 _ _ Shared02.fact293 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : ¬(CompletelyNormalSpace (TopologyByExample.OpenExtension (sp80))) :=
  propLogic13 _ _ fact211 («conditional_rule.open-extension-completely-normal» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic44 _ _ _ fact188 fact212 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact187 fact213
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension (sp80))) :=
  have _h490 : Nonempty (sp80) := condition195
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic46 _ _ _ fact188 fact215 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact216
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : PreconnectedSpace (TopologyByExample.OpenExtension (sp80)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80))) :=
  propLogic43 _ _ _ fact188 fact218 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : PreconnectedSpace (sp0) :=
  propLogic109 _ _ _ _ _ Shared01.fact369 fact187 Shared01.fact370 fact219
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (sp80)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80))) :=
  propLogic45 _ _ _ fact188 fact221 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact187 Shared01.fact372 fact222
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : TopologyByExample.ArcConnectedSpace (sp80) :=
  propLogic130 _ _ _ _ Shared02.fact297 Shared02.fact871 Shared02.fact878
    («conditional_rule.product-ultraconnected-arc-connected» (X := (TopologyByExample.Gao.Space))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp80)) :=
  have _h512 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h513 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact320 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (sp80)) :=
  propLogic91 _ _ _ fact224 fact225
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80))) :=
  propLogic43 _ _ _ fact188 fact226 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : TopologyByExample.ArcConnectedSpace (sp0) :=
  propLogic109 _ _ _ _ _ Shared01.fact369 fact187 Shared01.fact373 fact227
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : LocallyConnectedSpace (sp80) :=
  propLogic5 _ _ _ Shared02.fact289 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : LocallyConnectedSpace (TopologyByExample.OpenExtension (sp80)) :=
  propLogic14 _ _ fact229 («conditional_rule.open-extension-locally-connected» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80))) :=
  propLogic45 _ _ _ fact188 fact230 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : LocallyConnectedSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact187 Shared01.fact402 fact231
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(LocallyPathConnectedSpace (sp80)) :=
  have _h530 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h531 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact290 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension (sp80))) :=
  propLogic13 _ _ fact233 («conditional_rule.open-extension-locally-path-connected» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic46 _ _ _ fact188 fact234
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact235
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

private theorem fact237 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic47 _ _ fact188 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact237
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

private theorem fact239 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic24 _ _ fact188 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic1 _ _ fact239 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

private theorem condition241 : Nontrivial TopologyByExample.RudinArcSpace := by
  have h545 : Nontrivial TopologyByExample.RudinArcSpace := inferInstance
  exact h545

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  have _h546 : Nontrivial TopologyByExample.RudinArcSpace := condition241
  propLogic110 _ _ _ _ _ _ Shared01.fact369 fact187 Shared01.fact370 fact219 fact240
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic1 _ _ fact242 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

private theorem fact244 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic47 _ _ fact188 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact244
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic47 _ _ fact188 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact246
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic0 _ _ fact246 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact248
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic1 _ _ fact198 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact250
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic47 _ _ fact188 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.OpenExtension (sp80))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact252
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic0 _ _ fact189 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact254 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic0 _ _ fact252 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(DiscreteTopology (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact187 fact256 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic0 _ _ fact197 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact187 fact258 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))) :=
  propLogic8 _ _ _ fact231 fact235 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact187 fact260
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic111 _ _ _ _ _ Shared01.fact369 fact187 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : ¬(CompactSpace (sp0)) :=
  propLogic111 _ _ _ _ _ Shared01.fact369 fact187 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : ¬(ParacompactSpace (sp0)) :=
  propLogic149 _ _ _ _ _ Shared01.fact369 fact187 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (sp80)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : T0Space (sp49) :=
  propLogic137 _ _ _ Shared01.fact931 Shared03.fact291 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : T1Space (sp49) :=
  propLogic137 _ _ _ Shared01.fact920 Shared03.fact271 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : ¬(T2Space (sp49)) :=
  propLogic93 _ _ _ Shared03.fact267 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(T25Space (sp49)) :=
  propLogic93 _ _ _ Shared03.fact283 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact284 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(RegularSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact292 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(CompletelyRegularSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact279 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(NormalSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact275 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(CompletelyNormalSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact276 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(PerfectlyNormalSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact290 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition275 : Nonempty TopologyByExample.HewittStarDoubledCircle := by
  have h614 : Nonempty TopologyByExample.HewittStarDoubledCircle := inferInstance
  exact h614

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(PreconnectedSpace (sp49)) :=
  have _h613 : Nonempty TopologyByExample.RadialPlane := condition42
  have _h615 : Nonempty TopologyByExample.HewittStarDoubledCircle := condition275
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  have _h618 : Nonempty TopologyByExample.RadialPlane := condition42
  have _h619 : Nonempty TopologyByExample.HewittStarDoubledCircle := condition275
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.RadialPlane))
    (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact277 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : LocallyConnectedSpace (sp49) :=
  propLogic137 _ _ _ Shared01.fact926 Shared03.fact288 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : LocallyPathConnectedSpace (sp49) :=
  propLogic137 _ _ _ Shared01.fact925 Shared03.fact285
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact277 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic0 _ _ fact276 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact286 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic12 _ _ _ fact266 fact283 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  have _h636 : Nonempty TopologyByExample.RadialPlane := condition42
  have _h637 : Nonempty TopologyByExample.HewittStarDoubledCircle := condition275
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(TotallyDisconnectedSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact293 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : ¬(TotallySeparatedSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact295 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(ZeroDimensionalSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact296 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact294 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(DiscreteTopology (sp49)) :=
  propLogic93 _ _ _ Shared03.fact282 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact268 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact269 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : ¬(TopologyByExample.CountablyMetacompactSpace (sp49)) :=
  propLogic68 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : ¬(CompactSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact266 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(ParacompactSpace (sp49)) :=
  propLogic93 _ _ _ Shared03.fact265 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : ¬(T0Space (sp67)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(T1Space (sp67)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(T2Space (sp67)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(T25Space (sp67)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact249 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : RegularSpace (sp67) :=
  propLogic137 _ _ _ Shared03.fact704 Shared03.fact257 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact302 : ¬(CompletelyRegularSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact250 («conditional_rule.sum-completely-regular» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(NormalSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact246 («conditional_rule.sum-normal» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : ¬(CompletelyNormalSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact247 («conditional_rule.sum-completely-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : ¬(PerfectlyNormalSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact240 («conditional_rule.sum-perfectly-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition306 : Nonempty (WithTopology Bool ⊤) := by
  have h681 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h681
  have h680 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h681
    exact (inferInstance))
  exact h680

private theorem condition307 : Nonempty TopologyByExample.HewittCondensedRudinArc := by
  have h683 : Nonempty TopologyByExample.HewittCondensedRudinArc := inferInstance
  exact h683

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(PreconnectedSpace (sp67)) :=
  have _h682 : Nonempty (WithTopology Bool ⊤) := condition306
  have _h684 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  have _h687 : Nonempty (WithTopology Bool ⊤) := condition306
  have _h688 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact309 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : LocallyConnectedSpace (sp67) :=
  propLogic137 _ _ _ Shared03.fact631 Shared03.fact231 («conditional_rule.sum-locally-connected» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : LocallyPathConnectedSpace (sp67) :=
  propLogic137 _ _ _ Shared03.fact630 Shared03.fact227
    («conditional_rule.sum-locally-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic0 _ _ fact308 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic8 _ _ _ fact311 fact309 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : ¬(TopologyByExample.StronglyConnectedSpace (sp67)) :=
  have _h703 : Nonempty (WithTopology Bool ⊤) := condition306
  have _h704 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact260 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : ¬(TotallyDisconnectedSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact258 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(TotallySeparatedSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact261 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : ¬(ZeroDimensionalSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact263 («conditional_rule.sum-zero-dimensional» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact259 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : ¬(DiscreteTopology (sp67)) :=
  propLogic93 _ _ _ Shared03.fact251 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact241 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact242 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(TopologyByExample.CountablyMetacompactSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact235 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : ¬(CompactSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact238 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : ¬(ParacompactSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact255 («conditional_rule.sum-paracompact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(T0Space (sp45)) :=
  propLogic47 _ _ Shared03.fact253 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(T1Space (sp45)) :=
  propLogic1 _ _ fact328 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact330 : TopologyByExample.PathPreconnectedSpace (sp45) :=
  propLogic81 _ _ _ Shared03.fact253 Shared03.fact256
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic24 _ _ Shared03.fact253 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(T2Space (sp45)) :=
  propLogic10 _ _ _ fact330 fact331 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(T25Space (sp45)) :=
  propLogic1 _ _ fact332 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  propLogic0 _ _ fact333 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : RegularSpace (sp45) :=
  propLogic81 _ _ _ Shared03.fact253 Shared03.fact257
    («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(CompletelyRegularSpace (sp45)) :=
  propLogic120 _ _ _ Shared03.fact253 Shared03.fact250
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(NormalSpace (sp45)) :=
  propLogic84 _ _ _ Shared03.fact253 Shared03.fact246
    («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(CompletelyNormalSpace (sp45)) :=
  propLogic120 _ _ _ Shared03.fact253 Shared03.fact247
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic84 _ _ _ Shared03.fact253 Shared03.fact240
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : PreconnectedSpace (sp45) :=
  propLogic61 _ _ _ Shared03.fact253 Shared03.fact225
    («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : LocallyConnectedSpace (sp45) :=
  propLogic81 _ _ _ Shared03.fact253 Shared03.fact231
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : LocallyPathConnectedSpace (sp45) :=
  propLogic81 _ _ _ Shared03.fact253 Shared03.fact227
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic47 _ _ Shared03.fact253
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic24 _ _ Shared03.fact253 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic1 _ _ fact344 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  propLogic47 _ _ Shared03.fact253
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic47 _ _ Shared03.fact253
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic0 _ _ fact347 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic1 _ _ fact332 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic47 _ _ Shared03.fact253 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic0 _ _ fact328 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(WeaklyLocallyCompactSpace TopologyByExample.HewittCondensedRudinArc) :=
  propLogic27 _ _ _ Shared03.fact257 Shared03.fact250 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(WeaklyLocallyCompactSpace (sp45)) :=
  propLogic84 _ _ _ Shared03.fact253 fact352
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : ¬(DiscreteTopology (sp45)) :=
  propLogic0 _ _ fact353 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic0 _ _ fact339 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic0 _ _ fact355 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(TopologyByExample.CountablyMetacompactSpace (sp45)) :=
  propLogic120 _ _ _ Shared03.fact253 Shared03.fact235
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : ¬(CompactSpace (sp45)) :=
  propLogic120 _ _ _ Shared03.fact253 Shared03.fact238
    («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(ParacompactSpace (sp45)) :=
  propLogic84 _ _ _ Shared03.fact253 Shared03.fact255
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(T0Space (sp44)) :=
  propLogic47 _ _ Shared03.fact253 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(T1Space (sp44)) :=
  propLogic1 _ _ fact360 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : LocallyPathConnectedSpace (sp44) :=
  propLogic81 _ _ _ Shared03.fact253 Shared03.fact227
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic47 _ _ Shared03.fact253
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(T2Space (sp44)) :=
  propLogic10 _ _ _ fact362 fact363 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(T25Space (sp44)) :=
  propLogic1 _ _ fact364 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  propLogic0 _ _ fact365 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : RegularSpace (sp44) :=
  propLogic81 _ _ _ Shared03.fact253 Shared03.fact257
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic120 _ _ _ Shared03.fact253 Shared03.fact250
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(NormalSpace (sp44)) :=
  propLogic84 _ _ _ Shared03.fact253 Shared03.fact246
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic120 _ _ _ Shared03.fact253 Shared03.fact247
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic84 _ _ _ Shared03.fact253 Shared03.fact240
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : PreconnectedSpace (sp44) :=
  propLogic61 _ _ _ Shared03.fact253 Shared03.fact225
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : TopologyByExample.PathPreconnectedSpace (sp44) :=
  propLogic81 _ _ _ Shared03.fact253 Shared03.fact256
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : TopologyByExample.ArcConnectedSpace (sp44) :=
  propLogic61 _ _ _ Shared03.fact253 Shared03.fact229
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : LocallyConnectedSpace (sp44) :=
  propLogic81 _ _ _ Shared03.fact253 Shared03.fact231
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic24 _ _ Shared03.fact253 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact376 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  propLogic47 _ _ Shared03.fact253
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic47 _ _ Shared03.fact253
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic0 _ _ fact379 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic1 _ _ fact364 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(ZeroDimensionalSpace (sp44)) :=
  propLogic47 _ _ Shared03.fact253 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  propLogic0 _ _ fact360 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp44)))

private theorem fact384 : ¬(WeaklyLocallyCompactSpace (sp44)) :=
  propLogic84 _ _ _ Shared03.fact253 fact352
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(DiscreteTopology (sp44)) :=
  propLogic0 _ _ fact384 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic0 _ _ fact371 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic0 _ _ fact386 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(TopologyByExample.CountablyMetacompactSpace (sp44)) :=
  propLogic120 _ _ _ Shared03.fact253 Shared03.fact235
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(CompactSpace (sp44)) :=
  propLogic120 _ _ _ Shared03.fact253 Shared03.fact238
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(ParacompactSpace (sp44)) :=
  propLogic84 _ _ _ Shared03.fact253 Shared03.fact255
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : T0Space (sp53) :=
  propLogic138 _ _ _ Shared03.fact182 Shared03.fact248 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : T1Space (sp53) :=
  propLogic138 _ _ _ Shared03.fact173 Shared03.fact230 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : T2Space (sp53) :=
  propLogic138 _ _ _ Shared03.fact152 Shared03.fact226 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : T25Space (sp53) :=
  propLogic138 _ _ _ Shared03.fact151 Shared03.fact262 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  propLogic97 _ _ _ Shared03.fact249 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(RegularSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact162 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : ¬(CompletelyRegularSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(NormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact166 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition401 : Nonempty TopologyByExample.HalfDisc := by
  have h875 : Nonempty TopologyByExample.HalfDisc := inferInstance
  exact h875

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(PreconnectedSpace (sp53)) :=
  have _h876 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h877 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  have _h880 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h881 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.HalfDisc)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact403 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : LocallyConnectedSpace (sp53) :=
  propLogic138 _ _ _ Shared03.fact178 Shared03.fact231 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : LocallyPathConnectedSpace (sp53) :=
  propLogic138 _ _ _ Shared03.fact177 Shared03.fact227
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : TopologyByExample.LocallyArcConnectedSpace (sp53) :=
  propLogic138 _ _ _ Shared03.fact176 Shared03.fact228
    («conditional_rule.sum-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic0 _ _ fact402 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic12 _ _ _ fact392 fact409 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h898 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h899 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact183 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact186 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact181 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : ¬(DiscreteTopology (sp53)) :=
  propLogic100 _ _ _ Shared03.fact172 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact163 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact164 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(TopologyByExample.CountablyMetacompactSpace (sp53)) :=
  propLogic97 _ _ _ Shared03.fact235 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(CompactSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact160 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(ParacompactSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(T0Space (sp61)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : ¬(T1Space (sp61)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(T2Space (sp61)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(T25Space (sp61)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : RegularSpace (sp61) :=
  propLogic137 _ _ _ Shared03.fact821 Shared03.fact257 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(CompletelyRegularSpace (sp61)) :=
  propLogic93 _ _ _ Shared03.fact250 («conditional_rule.sum-completely-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(NormalSpace (sp61)) :=
  propLogic93 _ _ _ Shared03.fact246 («conditional_rule.sum-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(CompletelyNormalSpace (sp61)) :=
  propLogic93 _ _ _ Shared03.fact247 («conditional_rule.sum-completely-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(PerfectlyNormalSpace (sp61)) :=
  propLogic93 _ _ _ Shared03.fact240 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

private theorem condition432 : Nonempty ℝ := by
  have h943 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h943

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition433 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h944 : Nonempty ℝ := condition432
  let : Nonempty ℝ := h944
  have h945 : Nonempty (WithTopology Bool ⊤) := condition306
  let : Nonempty (WithTopology Bool ⊤) := h945
  have h942 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h942

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(PreconnectedSpace (sp61)) :=
  have _h946 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h947 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  have _h950 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h951 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact435 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : LocallyConnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact209 Shared03.fact231 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : LocallyPathConnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact210 Shared03.fact227
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : TopologyByExample.LocallyArcConnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared01.fact205 Shared03.fact228
    («conditional_rule.sum-locally-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic0 _ _ fact434 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp61)))

private theorem fact441 : ¬(TopologyByExample.HasCountableDispersionSet (sp61)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic1 _ _ fact441 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  have _h968 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h969 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(TotallyDisconnectedSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(TotallySeparatedSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(ZeroDimensionalSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(DiscreteTopology (sp61)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(TopologyByExample.CountablyMetacompactSpace (sp61)) :=
  propLogic93 _ _ _ Shared03.fact235 («conditional_rule.sum-countably-metacompact» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(CompactSpace (sp61)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(ParacompactSpace (sp61)) :=
  propLogic93 _ _ _ Shared03.fact255 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : T0Space (sp35) :=
  propLogic178 _ _ Shared03.fact248 Shared03.fact248 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : T1Space (sp35) :=
  propLogic178 _ _ Shared03.fact230 Shared03.fact230 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : T2Space (sp35) :=
  propLogic178 _ _ Shared03.fact226 Shared03.fact226 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : T25Space (sp35) :=
  propLogic178 _ _ Shared03.fact262 Shared03.fact262 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact249 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : RegularSpace (sp35) :=
  propLogic178 _ _ Shared03.fact257 Shared03.fact257 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(CompletelyRegularSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact250 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : ¬(NormalSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact246 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact247 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact240 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : ¬(PreconnectedSpace (sp35)) :=
  have _h1014 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h1015 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  have _h1018 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h1019 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic0 _ _ fact466 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : LocallyConnectedSpace (sp35) :=
  propLogic178 _ _ Shared03.fact231 Shared03.fact231 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : LocallyPathConnectedSpace (sp35) :=
  propLogic178 _ _ Shared03.fact227 Shared03.fact227 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : TopologyByExample.LocallyArcConnectedSpace (sp35) :=
  propLogic178 _ _ Shared03.fact228 Shared03.fact228 («conditional_rule.sum-locally-arc-connected»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic0 _ _ fact465 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact260 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic12 _ _ _ fact456 fact472 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  have _h1036 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h1037 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact258 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact261 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact263 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact259 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(DiscreteTopology (sp35)) :=
  propLogic179 _ _ Shared03.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact241 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact242 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : ¬(TopologyByExample.CountablyMetacompactSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact235 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : ¬(CompactSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact238 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : ¬(ParacompactSpace (sp35)) :=
  propLogic179 _ _ Shared03.fact255 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : T0Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact182 Shared03.fact248
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : T1Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact173 Shared03.fact230
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : T2Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact152 Shared03.fact226
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : T25Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact151 Shared03.fact262
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact249
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(RegularSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact162
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact168
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : ¬(NormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact166
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact167
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact180
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : PreconnectedSpace (sp25) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact169 Shared03.fact225
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : TopologyByExample.PathPreconnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact153 Shared03.fact256
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : TopologyByExample.ArcConnectedSpace (sp25) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact154 Shared03.fact229
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : LocallyConnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact178 Shared03.fact231
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : LocallyPathConnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact177 Shared03.fact227
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : TopologyByExample.LocallyArcConnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact176 Shared03.fact228
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.HalfDisc) :=
  propLogic1 _ _ Shared03.fact157 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (TopologyByExample.HalfDisc)))

private theorem condition502 : Nontrivial TopologyByExample.HewittCondensedRudinArc := by
  have h1094 : Nontrivial TopologyByExample.HewittCondensedRudinArc := inferInstance
  exact h1094

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  have _h1095 : Nontrivial TopologyByExample.HewittCondensedRudinArc := condition502
  propLogic69 _ _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact169 Shared03.fact225
    fact501 («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.HalfDisc)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic1 _ _ fact503 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact156
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact184
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact183
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact185
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact186
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact181
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(DiscreteTopology (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact172
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact163
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact164
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : ¬(TopologyByExample.CountablyMetacompactSpace (sp25)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : ¬(CompactSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : ¬(ParacompactSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact253 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(T0Space (sp60)) :=
  have _h1124 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1125 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.product-t0» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : ¬(T1Space (sp60)) :=
  have _h1128 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1129 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.product-t1» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : ¬(T2Space (sp60)) :=
  have _h1132 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1133 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.product-t2» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(T25Space (sp60)) :=
  have _h1136 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1137 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.product-urysohn» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  have _h1140 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1141 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.product-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : RegularSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact821 Shared03.fact257 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(CompletelyRegularSpace (sp60)) :=
  have _h1146 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1147 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic93 _ _ _ Shared03.fact250 («conditional_rule.product-completely-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : ¬(NormalSpace (sp60)) :=
  have _h1150 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  propLogic28 _ _ Shared03.fact246 («conditional_rule.product-normal-second-factor» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(CompletelyNormalSpace (sp60)) :=
  have _h1153 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  propLogic28 _ _ Shared03.fact247 («conditional_rule.product-completely-normal-second-factor» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(PerfectlyNormalSpace (sp60)) :=
  have _h1156 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  propLogic28 _ _ Shared03.fact240 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : PreconnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared01.fact184 Shared03.fact225 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : TopologyByExample.PathPreconnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared01.fact223 Shared03.fact256 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : TopologyByExample.ArcConnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact812 Shared03.fact229 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : LocallyConnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared01.fact209 Shared03.fact231 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : LocallyPathConnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared01.fact210 Shared03.fact227 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : TopologyByExample.LocallyArcConnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared01.fact205 Shared03.fact228 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic194 _ _ _ Shared01.fact227 Shared03.fact232
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic1 _ _ fact533 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  have _h1175 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1176 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact226 («conditional_rule.product-strongly-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  have _h1179 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1180 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.product-totally-path-disconnected» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(TotallyDisconnectedSpace (sp60)) :=
  have _h1183 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1184 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.product-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(TotallySeparatedSpace (sp60)) :=
  have _h1187 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1188 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.product-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(ZeroDimensionalSpace (sp60)) :=
  have _h1191 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1192 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.product-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  have _h1195 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1196 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.product-scattered» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(DiscreteTopology (sp60)) :=
  have _h1199 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic28 _ _ Shared01.fact192 («conditional_rule.product-discrete-first-factor» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  have _h1202 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1203 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.product-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  have _h1206 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1207 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.product-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(TopologyByExample.CountablyMetacompactSpace (sp60)) :=
  have _h1210 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  propLogic28 _ _ Shared03.fact235 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(CompactSpace (sp60)) :=
  have _h1213 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h1214 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.product-compact» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : ¬(ParacompactSpace (sp60)) :=
  have _h1217 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  propLogic28 _ _ Shared03.fact255 («conditional_rule.product-paracompact-second-factor» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : T0Space (sp56) :=
  propLogic105 _ _ Shared03.fact248 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : T1Space (sp56) :=
  propLogic105 _ _ Shared03.fact230 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : T2Space (sp56) :=
  propLogic4 _ _ Shared03.fact226 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : T25Space (sp56) :=
  propLogic105 _ _ Shared03.fact262 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic107 _ _ Shared03.fact249 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : RegularSpace (sp56) :=
  propLogic4 _ _ Shared03.fact257 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(CompletelyRegularSpace (sp56)) :=
  propLogic107 _ _ Shared03.fact250 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(NormalSpace (sp56)) :=
  propLogic32 _ _ Shared03.fact246 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : ¬(CompletelyNormalSpace (sp56)) :=
  propLogic32 _ _ Shared03.fact247 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic13 _ _ Shared03.fact240 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : TopologyByExample.PathPreconnectedSpace (sp56) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : PreconnectedSpace (sp56) :=
  propLogic3 _ _ fact557 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : TopologyByExample.ArcConnectedSpace (sp56) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : LocallyConnectedSpace (sp56) :=
  propLogic4 _ _ Shared03.fact231 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : LocallyPathConnectedSpace (sp56) :=
  propLogic18 _ _ Shared03.fact227 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : TopologyByExample.LocallyArcConnectedSpace (sp56) :=
  propLogic18 _ _ Shared03.fact228 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  have _h1252 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic1 _ _ fact563 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  have _h1257 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic32 _ _ Shared03.fact241 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : ¬(DiscreteTopology (sp56)) :=
  propLogic0 _ _ fact566 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic10 _ _ _ fact561 fact567 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic9 _ _ _ fact558 fact567 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic1 _ _ fact551 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(ZeroDimensionalSpace (sp56)) :=
  have _h1270 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  have _h1273 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic32 _ _ Shared03.fact242
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(TopologyByExample.CountablyMetacompactSpace (sp56)) :=
  propLogic107 _ _ Shared03.fact235 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(CompactSpace (sp56)) :=
  propLogic32 _ _ Shared03.fact238 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(ParacompactSpace (sp56)) :=
  propLogic13 _ _ Shared03.fact255 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))

private theorem condition577 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) := by
  have h1284 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    inferInstance
  exact h1284

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(T0Space (sp2)) :=
  have _h1285 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1286 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(T1Space (sp2)) :=
  have _h1289 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1290 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(T2Space (sp2)) :=
  have _h1293 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1294 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(T25Space (sp2)) :=
  have _h1297 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1298 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  have _h1301 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1302 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : RegularSpace (sp2) :=
  propLogic5 _ _ _ Shared01.fact1152 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (WithTopology Bool ⊤)))

private theorem fact584 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic173 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared03.fact744
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(CompletelyRegularSpace (sp2)) :=
  have _h1309 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1310 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact584 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

private theorem fact586 : ¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic112 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared03.fact727
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(NormalSpace (sp2)) :=
  have _h1315 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact586 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

private theorem fact588 : ¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic173 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared01.fact260
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(CompletelyNormalSpace (sp2)) :=
  have _h1320 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact588 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

private theorem fact590 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic112 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared01.fact270
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(PerfectlyNormalSpace (sp2)) :=
  have _h1325 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact590 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : PreconnectedSpace (sp2) :=
  propLogic5 _ _ _ Shared01.fact1142 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic5 _ _ _ Shared01.fact1150 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (WithTopology Bool ⊤)))

private theorem fact594 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) :=
  propLogic112 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared01.fact266
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : TopologyByExample.ArcConnectedSpace (sp2) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared01.fact1134 fact594
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(LocallyConnectedSpace (sp2)) :=
  have _h1336 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1337 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared01.fact1147 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(LocallyPathConnectedSpace (sp2)) :=
  have _h1340 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1341 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared01.fact1148 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic0 _ _ fact597 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp2)))

private theorem fact599 : ¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic173 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared01.fact263
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

private theorem fact600 : ¬(Subsingleton (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic1 _ _ fact599 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  propLogic167 _ _ _ fact600 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact601 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : TopologyByExample.StronglyConnectedSpace (sp2) :=
  propLogic5 _ _ _ Shared01.fact1153 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  have _h1356 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1357 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : ¬(TotallyDisconnectedSpace (sp2)) :=
  have _h1360 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1361 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(TotallySeparatedSpace (sp2)) :=
  have _h1364 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1365 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

private theorem fact607 : ¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic112 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared01.fact275
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : ¬(ZeroDimensionalSpace (sp2)) :=
  have _h1370 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1371 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact607 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  have _h1374 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1375 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(DiscreteTopology (sp2)) :=
  have _h1378 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact599 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  have _h1381 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1382 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  have _h1385 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1386 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(TopologyByExample.CountablyMetacompactSpace (sp2)) :=
  have _h1389 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared01.fact1144 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

private theorem fact614 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic173 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared01.fact250
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(CompactSpace (sp2)) :=
  have _h1394 : Nonempty (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
    condition577
  have _h1395 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact614 («conditional_rule.product-compact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

private theorem fact616 : ¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic112 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared01.fact269
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(ParacompactSpace (sp2)) :=
  have _h1400 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact616 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : T0Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact741 Shared03.fact248
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : T1Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact735 Shared03.fact230
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : T2Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact734 Shared03.fact226
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : T25Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact274 Shared03.fact262
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact743
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : RegularSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact721 Shared03.fact257
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact744
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(NormalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact727
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact260
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact270
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : PreconnectedSpace (sp15) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact261 Shared03.fact225
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : TopologyByExample.PathPreconnectedSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact240 Shared03.fact256
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : TopologyByExample.ArcConnectedSpace (sp15) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact241 Shared03.fact229
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(LocallyConnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  have _h1435 : Nontrivial TopologyByExample.HewittCondensedRudinArc := condition502
  propLogic69 _ _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact261 Shared03.fact225
    Shared01.fact267 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic1 _ _ fact634 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : TopologyByExample.StronglyConnectedSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact720 Shared03.fact224
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact266
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact272
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact273
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact275
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact271
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(DiscreteTopology (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact263
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact252
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact253
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(TopologyByExample.CountablyMetacompactSpace (sp15)) :=
  propLogic71 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(CompactSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact250
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(ParacompactSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact253 Shared01.fact269
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : T0Space (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared02.fact839 Shared03.fact248
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : T1Space (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared02.fact799 Shared03.fact230
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : T2Space (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared02.fact798 Shared03.fact226
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(T25Space (sp23)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact249
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : ¬(RegularSpace (sp23)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : ¬(CompletelyRegularSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact250
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(NormalSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact246
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact247
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact240
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : PreconnectedSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared02.fact820 Shared03.fact225
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(TopologyByExample.PathPreconnectedSpace (sp23)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic111 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : LocallyConnectedSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared02.fact826 Shared03.fact231
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  have _h1496 : Nontrivial TopologyByExample.HewittCondensedRudinArc := condition502
  propLogic110 _ _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared02.fact820 Shared03.fact225
    Shared01.fact486 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic1 _ _ fact664 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : TopologyByExample.StronglyConnectedSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared01.fact494 Shared03.fact224
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact258
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact261
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact263
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact259
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : ¬(DiscreteTopology (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact241
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact242
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(TopologyByExample.CountablyMetacompactSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(CompactSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact238
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(ParacompactSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact253 Shared03.fact255
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : T0Space (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact330 Shared03.fact248
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : T1Space (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact329 Shared03.fact230
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : T2Space (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact356 Shared03.fact226
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : T25Space (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact355 Shared03.fact262
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact332
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : RegularSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact328 Shared03.fact257
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact333
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(NormalSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact341
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact342
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact352
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : PreconnectedSpace (sp9) :=
  propLogic70 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact337 Shared03.fact225
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(TopologyByExample.PathPreconnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact326
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact327
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : LocallyConnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact336 Shared03.fact231
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact338
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact348
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  have _h1557 : Nontrivial TopologyByExample.HewittCondensedRudinArc := condition502
  propLogic69 _ _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact337 Shared03.fact225
    Shared02.fact347 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic1 _ _ fact694 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : TopologyByExample.StronglyConnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact331 Shared03.fact224
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic74 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact353
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact357
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact358
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact354
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(DiscreteTopology (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact344
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact350
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact339
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(TopologyByExample.CountablyMetacompactSpace (sp9)) :=
  propLogic71 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(CompactSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact335
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(ParacompactSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact253 Shared02.fact351
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition708 : Nonempty TopologyByExample.KhalimskyLine := by
  have h1588 : Nonempty TopologyByExample.KhalimskyLine := inferInstance
  exact h1588

private theorem condition709 : Nonempty (sp70) := by
  have h1587 : Nonempty TopologyByExample.Gao.Space := condition10
  let : Nonempty TopologyByExample.Gao.Space := h1587
  have h1589 : Nonempty TopologyByExample.KhalimskyLine := condition708
  let : Nonempty TopologyByExample.KhalimskyLine := h1589
  have h1586 : Nonempty (sp70) := inferInstance
  exact h1586

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(T0Space (sp33)) :=
  have _h1590 : Nonempty (sp70) := condition709
  have _h1591 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(T1Space (sp33)) :=
  have _h1594 : Nonempty (sp70) := condition709
  have _h1595 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(T2Space (sp33)) :=
  have _h1598 : Nonempty (sp70) := condition709
  have _h1599 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : ¬(T25Space (sp33)) :=
  have _h1602 : Nonempty (sp70) := condition709
  have _h1603 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  have _h1606 : Nonempty (sp70) := condition709
  have _h1607 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (sp70)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(RegularSpace (sp70)) :=
  have _h1611 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1612 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact315 («conditional_rule.product-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : ¬(RegularSpace (sp33)) :=
  have _h1614 : Nonempty (sp70) := condition709
  have _h1615 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact715 («conditional_rule.product-regular» (X := (sp70)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(CompletelyRegularSpace (sp70)) :=
  have _h1619 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1620 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact296 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(CompletelyRegularSpace (sp33)) :=
  have _h1622 : Nonempty (sp70) := condition709
  have _h1623 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact717 («conditional_rule.product-completely-regular» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(NormalSpace (sp70)) :=
  have _h1627 : Nonempty TopologyByExample.Gao.Space := condition10
  propLogic28 _ _ Shared03.fact528 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : ¬(NormalSpace (sp33)) :=
  have _h1629 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact719 («conditional_rule.product-normal-first-factor» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : ¬(CompletelyNormalSpace (sp70)) :=
  have _h1633 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic28 _ _ Shared02.fact293 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(CompletelyNormalSpace (sp33)) :=
  have _h1635 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact721 («conditional_rule.product-completely-normal-first-factor» (X := (sp70))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : ¬(PerfectlyNormalSpace (sp70)) :=
  have _h1639 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic28 _ _ Shared02.fact312 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : ¬(PerfectlyNormalSpace (sp33)) :=
  have _h1641 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact723 («conditional_rule.product-perfectly-normal-first-factor» (X := (sp70))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : PreconnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact299 Shared03.fact524 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : PreconnectedSpace (sp33) :=
  propLogic5 _ _ _ fact725 Shared03.fact615 (fun _ _ ↦ «conditional_rule.product-connected.forward»
    (X := (sp70)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : TopologyByExample.PathPreconnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact298 Shared03.fact546 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : TopologyByExample.PathPreconnectedSpace (sp33) :=
  propLogic5 _ _ _ fact727 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (sp70)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : Countable (sp70) :=
  propLogic5 _ _ _ Shared02.fact300 Shared03.fact525 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : Countable (sp33) :=
  propLogic5 _ _ _ fact729 Shared03.fact595 (fun _ _ ↦ «conditional_rule.product-countable.forward»
    (X := (sp70)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : ¬(DiscreteTopology (sp70)) :=
  have _h1659 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic28 _ _ Shared02.fact302 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : ¬(DiscreteTopology (sp33)) :=
  have _h1661 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact731 («conditional_rule.product-discrete-first-factor» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

private theorem fact733 : ¬(Subsingleton (sp33)) :=
  propLogic1 _ _ fact732 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic12 _ _ _ fact730 fact733 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : LocallyConnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact289 Shared03.fact545 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : LocallyConnectedSpace (sp33) :=
  propLogic5 _ _ _ fact735 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (sp70)) (Y := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(LocallyPathConnectedSpace (sp70)) :=
  have _h1671 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1672 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact290 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(LocallyPathConnectedSpace (sp33)) :=
  have _h1674 : Nonempty (sp70) := condition709
  have _h1675 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact737 («conditional_rule.product-locally-path-connected» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic0 _ _ fact738 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp33)))

private theorem fact740 : ¬(Subsingleton (sp70)) :=
  propLogic1 _ _ fact731 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  propLogic167 _ _ _ fact740 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic1 _ _ fact741 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : TopologyByExample.StronglyConnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact294 Shared03.fact526 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : TopologyByExample.StronglyConnectedSpace (sp33) :=
  propLogic5 _ _ _ fact743 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (sp70)) (Y := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  have _h1690 : Nonempty (sp70) := condition709
  have _h1691 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (sp70)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : ¬(TotallyDisconnectedSpace (sp33)) :=
  have _h1694 : Nonempty (sp70) := condition709
  have _h1695 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X := (sp70))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(TotallySeparatedSpace (sp33)) :=
  have _h1698 : Nonempty (sp70) := condition709
  have _h1699 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X := (sp70)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : ¬(ZeroDimensionalSpace (sp70)) :=
  have _h1703 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1704 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact323 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : ¬(ZeroDimensionalSpace (sp33)) :=
  have _h1706 : Nonempty (sp70) := condition709
  have _h1707 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact748 («conditional_rule.product-zero-dimensional» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  have _h1710 : Nonempty (sp70) := condition709
  have _h1711 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  have _h1714 : Nonempty (sp70) := condition709
  have _h1715 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  have _h1718 : Nonempty (sp70) := condition709
  have _h1719 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (sp70)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(TopologyByExample.CountablyMetacompactSpace (sp70)) :=
  have _h1723 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic28 _ _ Shared02.fact284 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(TopologyByExample.CountablyMetacompactSpace (sp33)) :=
  have _h1725 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact753 («conditional_rule.product-countably-metacompact-first-factor» (X :=
    (sp70)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(CompactSpace (sp70)) :=
  have _h1729 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1730 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact287 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(CompactSpace (sp33)) :=
  have _h1732 : Nonempty (sp70) := condition709
  have _h1733 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact755 («conditional_rule.product-compact» (X := (sp70)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(ParacompactSpace (sp70)) :=
  have _h1737 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic28 _ _ Shared02.fact311 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : ¬(ParacompactSpace (sp33)) :=
  have _h1739 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact757 («conditional_rule.product-paracompact-first-factor» (X := (sp70)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : T0Space (sp70) :=
  propLogic5 _ _ _ Shared02.fact317 Shared03.fact533 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(T1Space (sp70)) :=
  have _h1744 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1745 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact318 («conditional_rule.product-t1» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(T2Space (sp70)) :=
  have _h1748 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1749 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact308 («conditional_rule.product-t2» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : ¬(T25Space (sp70)) :=
  have _h1752 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1753 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact322 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp70)) :=
  have _h1756 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1757 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact304 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  propLogic12 _ _ _ fact729 fact740 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact737 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic167 _ _ _ Shared02.fact303 Shared03.fact518
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic1 _ _ fact766 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  have _h1768 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1769 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact320 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TotallyDisconnectedSpace (sp70)) :=
  have _h1772 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1773 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact319 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(TotallySeparatedSpace (sp70)) :=
  have _h1776 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1777 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact321 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  have _h1780 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1781 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact316 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  have _h1784 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1785 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact309 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  have _h1788 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1789 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic100 _ _ _ Shared02.fact291 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.KhalimskyLine)))

private theorem condition774 : Nonempty TopologyByExample.InterlockingInterval := by
  have h1793 : Nonempty TopologyByExample.InterlockingInterval := inferInstance
  exact h1793

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : ¬(T0Space (sp57)) :=
  have _h1792 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1794 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic97 _ _ _ Shared01.fact167 («conditional_rule.product-t0» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : ¬(T1Space (sp57)) :=
  have _h1797 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1798 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact318 («conditional_rule.product-t1» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : ¬(T2Space (sp57)) :=
  have _h1801 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1802 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact308 («conditional_rule.product-t2» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : ¬(T25Space (sp57)) :=
  have _h1805 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1806 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact322 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp57)) :=
  have _h1809 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1810 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact304 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(RegularSpace (sp57)) :=
  have _h1813 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1814 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact315 («conditional_rule.product-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ¬(CompletelyRegularSpace (sp57)) :=
  have _h1817 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1818 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact296 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : ¬(NormalSpace (sp57)) :=
  have _h1821 : Nonempty TopologyByExample.Gao.Space := condition10
  propLogic28 _ _ Shared00.fact481 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : ¬(CompletelyNormalSpace (sp57)) :=
  have _h1824 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic28 _ _ Shared02.fact293 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(PerfectlyNormalSpace (sp57)) :=
  have _h1827 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic28 _ _ Shared02.fact312 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : PreconnectedSpace (sp57) :=
  propLogic5 _ _ _ Shared02.fact299 Shared01.fact163 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : TopologyByExample.PathPreconnectedSpace (sp57) :=
  propLogic5 _ _ _ Shared02.fact298 Shared01.fact162 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : TopologyByExample.ArcConnectedSpace (sp57) :=
  propLogic130 _ _ _ _ Shared02.fact297 Shared01.fact156 Shared01.fact170
    («conditional_rule.product-ultraconnected-arc-connected» (X := (TopologyByExample.Gao.Space))
    (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : LocallyConnectedSpace (sp57) :=
  propLogic5 _ _ _ Shared02.fact289 Shared01.fact161 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : ¬(LocallyPathConnectedSpace (sp57)) :=
  have _h1838 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1839 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact290 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact789 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic167 _ _ _ Shared02.fact303 Shared00.fact485
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact791 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : TopologyByExample.StronglyConnectedSpace (sp57) :=
  propLogic5 _ _ _ Shared02.fact294 Shared00.fact470 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y
    := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp57)) :=
  have _h1850 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1851 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact320 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : ¬(TotallyDisconnectedSpace (sp57)) :=
  have _h1854 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1855 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact319 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(TotallySeparatedSpace (sp57)) :=
  have _h1858 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1859 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact321 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(ZeroDimensionalSpace (sp57)) :=
  have _h1862 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1863 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact323 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  have _h1866 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1867 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact316 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(DiscreteTopology (sp57)) :=
  have _h1870 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic28 _ _ Shared02.fact302 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  have _h1873 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1874 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact309 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  have _h1877 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1878 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact291 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(TopologyByExample.CountablyMetacompactSpace (sp57)) :=
  have _h1881 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic28 _ _ Shared02.fact284 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(CompactSpace (sp57)) :=
  have _h1884 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h1885 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic100 _ _ _ Shared02.fact287 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(ParacompactSpace (sp57)) :=
  have _h1888 : Nonempty TopologyByExample.InterlockingInterval := condition774
  propLogic28 _ _ Shared02.fact311 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (TopologyByExample.InterlockingInterval)))

private theorem condition805 : Nonempty (sp8) := by
  have h1891 : Nonempty (sp8) := inferInstance
  exact h1891

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(T0Space (sp1)) :=
  have _h1892 : Nonempty (sp8) := condition805
  have _h1893 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(T1Space (sp1)) :=
  have _h1896 : Nonempty (sp8) := condition805
  have _h1897 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(T2Space (sp1)) :=
  have _h1900 : Nonempty (sp8) := condition805
  have _h1901 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(T25Space (sp1)) :=
  have _h1904 : Nonempty (sp8) := condition805
  have _h1905 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  have _h1908 : Nonempty (sp8) := condition805
  have _h1909 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (sp8)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : RegularSpace (sp1) :=
  propLogic5 _ _ _ Shared00.fact1091 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (sp8)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : ¬(CompletelyRegularSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact194
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : ¬(CompletelyRegularSpace (sp1)) :=
  have _h1916 : Nonempty (sp8) := condition805
  have _h1917 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact812 («conditional_rule.product-completely-regular» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : ¬(NormalSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact201
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(NormalSpace (sp1)) :=
  have _h1922 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact814 («conditional_rule.product-normal-first-factor» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : ¬(CompletelyNormalSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact202
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(CompletelyNormalSpace (sp1)) :=
  have _h1927 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact816 («conditional_rule.product-completely-normal-first-factor» (X := (sp8))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact217
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : ¬(PerfectlyNormalSpace (sp1)) :=
  have _h1932 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact818 («conditional_rule.product-perfectly-normal-first-factor» (X := (sp8)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : PreconnectedSpace (sp1) :=
  propLogic5 _ _ _ Shared00.fact1080 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (sp8)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic5 _ _ _ Shared00.fact1089 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (sp8)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : TopologyByExample.ArcConnectedSpace (sp8) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact189 Shared03.fact229
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedBernsteinCone))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact220
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : TopologyByExample.ArcConnectedSpace (sp1) :=
  propLogic130 _ _ _ _ Shared03.fact695 fact822 fact823
    («conditional_rule.product-arc-connected-ultraconnected» (X := (sp8)) (Y := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : LocallyConnectedSpace (sp1) :=
  propLogic5 _ _ _ Shared00.fact1086 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (sp8)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(LocallyPathConnectedSpace (sp1)) :=
  have _h1947 : Nonempty (sp8) := condition805
  have _h1948 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared00.fact1087 («conditional_rule.product-locally-path-connected» (X :=
    (sp8)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic0 _ _ fact826 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(DiscreteTopology (sp8)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact206
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(Subsingleton (sp8)) :=
  propLogic1 _ _ fact828 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  propLogic167 _ _ _ fact829 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact830 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : TopologyByExample.StronglyConnectedSpace (sp1) :=
  propLogic5 _ _ _ Shared00.fact1092 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (sp8)) (Y := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  have _h1963 : Nonempty (sp8) := condition805
  have _h1964 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (sp8)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(TotallyDisconnectedSpace (sp1)) :=
  have _h1967 : Nonempty (sp8) := condition805
  have _h1968 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X := (sp8))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(TotallySeparatedSpace (sp1)) :=
  have _h1971 : Nonempty (sp8) := condition805
  have _h1972 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X := (sp8)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact205
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(ZeroDimensionalSpace (sp1)) :=
  have _h1977 : Nonempty (sp8) := condition805
  have _h1978 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact836 («conditional_rule.product-zero-dimensional» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  have _h1981 : Nonempty (sp8) := condition805
  have _h1982 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(DiscreteTopology (sp1)) :=
  have _h1985 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact828 («conditional_rule.product-discrete-first-factor» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  have _h1988 : Nonempty (sp8) := condition805
  have _h1989 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  have _h1992 : Nonempty (sp8) := condition805
  have _h1993 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X := (sp8))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(TopologyByExample.CountablyMetacompactSpace (sp1)) :=
  have _h1996 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared00.fact1082 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (sp8)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(CompactSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact196
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(CompactSpace (sp1)) :=
  have _h2001 : Nonempty (sp8) := condition805
  have _h2002 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact843 («conditional_rule.product-compact» (X := (sp8)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : ¬(ParacompactSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact216
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedBernsteinCone))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : ¬(ParacompactSpace (sp1)) :=
  have _h2007 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact845 («conditional_rule.product-paracompact-first-factor» (X := (sp8)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : T0Space (sp8) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact219 Shared03.fact248
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : T1Space (sp8) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact209 Shared03.fact230
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : T2Space (sp8) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact187 Shared03.fact226
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : T25Space (sp8) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact223 Shared03.fact262
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact208
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact221
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact222
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact218
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact215
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact253 Shared03.fact198
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(T0Space (sp80)) :=
  have _h2032 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2033 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(T1Space (sp80)) :=
  have _h2036 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2037 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact318 («conditional_rule.product-t1» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(T2Space (sp80)) :=
  have _h2040 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2041 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact308 («conditional_rule.product-t2» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(T25Space (sp80)) :=
  have _h2044 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2045 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact322 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp80)) :=
  have _h2048 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2049 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact304 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(RegularSpace (sp80)) :=
  have _h2052 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2053 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact315 («conditional_rule.product-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(CompletelyRegularSpace (sp80)) :=
  have _h2056 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2057 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact296 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : NormalSpace (sp80) :=
  have _h2060 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic45 _ _ _ Shared02.fact875 Shared02.fact310 («conditional_rule.product-indiscrete-normal»
    (X := (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(PerfectlyNormalSpace (sp80)) :=
  have _h2063 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic28 _ _ Shared02.fact312 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : PreconnectedSpace (sp80) :=
  propLogic5 _ _ _ Shared02.fact299 Shared00.fact439 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : TopologyByExample.PathPreconnectedSpace (sp80) :=
  propLogic5 _ _ _ Shared02.fact298 Shared00.fact452 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp80)) :=
  propLogic0 _ _ fact233 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(TopologyByExample.BiconnectedSpace (sp80)) :=
  propLogic167 _ _ _ Shared02.fact303 Shared02.fact876
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(TopologyByExample.HasDispersionPoint (sp80)) :=
  propLogic1 _ _ fact870 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : TopologyByExample.StronglyConnectedSpace (sp80) :=
  propLogic5 _ _ _ Shared02.fact294 Shared02.fact1139 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(TotallyDisconnectedSpace (sp80)) :=
  have _h2078 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2079 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact319 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(TotallySeparatedSpace (sp80)) :=
  have _h2082 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2083 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact321 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : ¬(ZeroDimensionalSpace (sp80)) :=
  have _h2086 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2087 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact323 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(TopologyByExample.ScatteredSpace (sp80)) :=
  have _h2090 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2091 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact316 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(DiscreteTopology (sp80)) :=
  have _h2094 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic28 _ _ Shared02.fact302 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(TopologicalSpace.MetrizableSpace (sp80)) :=
  have _h2097 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2098 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact309 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp80)) :=
  have _h2101 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2102 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact291 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(TopologyByExample.CountablyMetacompactSpace (sp80)) :=
  have _h2105 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic28 _ _ Shared02.fact284 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : ¬(CompactSpace (sp80)) :=
  have _h2108 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2109 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic100 _ _ _ Shared02.fact287 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(ParacompactSpace (sp80)) :=
  have _h2112 : Nonempty (WithTopology (ℝ) ⊤) := condition74
  propLogic28 _ _ Shared02.fact311 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : T0Space (sp79) :=
  propLogic49 _ _ _ Shared02.fact317 Shared01.fact957 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (Topology.WithUpper ℝ)))

private theorem condition884 : Nonempty (Topology.WithUpper ℝ) := by
  have h2119 : Nontrivial ℝ := inferInstance
  let : Nontrivial ℝ := h2119
  have h2120 : Nonempty ℝ := (by
    let X := ℝ
    let h_nontrivial := h2119
    exact (inferInstance))
  let : Nonempty ℝ := h2120
  have h2118 : Nonempty (Topology.WithUpper ℝ) := (by
    let X := ℝ
    let h_nontrivial := h2119
    let h_nonempty := h2120
    exact (inferInstance))
  exact h2118

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : ¬(T1Space (sp79)) :=
  have _h2117 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2121 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact318 («conditional_rule.product-t1» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : ¬(T2Space (sp79)) :=
  have _h2124 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2125 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact308 («conditional_rule.product-t2» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : ¬(T25Space (sp79)) :=
  have _h2128 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2129 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact322 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp79)) :=
  have _h2132 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2133 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact304 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : ¬(RegularSpace (sp79)) :=
  have _h2136 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2137 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact315 («conditional_rule.product-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(CompletelyRegularSpace (sp79)) :=
  have _h2140 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2141 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact296 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

private theorem fact891 : TopologyByExample.UltraconnectedSpace (sp79) :=
  propLogic49 _ _ _ Shared02.fact297 Shared01.fact948 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : NormalSpace (sp79) :=
  propLogic3 _ _ fact891 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : ¬(CompletelyNormalSpace (sp79)) :=
  have _h2148 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic28 _ _ Shared02.fact293 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : ¬(PerfectlyNormalSpace (sp79)) :=
  have _h2151 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic28 _ _ Shared02.fact312 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : PreconnectedSpace (sp79) :=
  propLogic49 _ _ _ Shared02.fact299 Shared01.fact943 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : TopologyByExample.PathPreconnectedSpace (sp79) :=
  propLogic49 _ _ _ Shared02.fact298 Shared01.fact942 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : TopologyByExample.ArcConnectedSpace (sp79) :=
  propLogic130 _ _ _ _ Shared02.fact297 Shared01.fact936 Shared01.fact959
    («conditional_rule.product-ultraconnected-arc-connected» (X := (TopologyByExample.Gao.Space))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : LocallyConnectedSpace (sp79) :=
  propLogic49 _ _ _ Shared02.fact289 Shared01.fact952 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(LocallyPathConnectedSpace (sp79)) :=
  have _h2162 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2163 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact290 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp79)) :=
  propLogic0 _ _ fact899 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(TopologyByExample.BiconnectedSpace (sp79)) :=
  propLogic194 _ _ _ Shared02.fact303 Shared01.fact956
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(TopologyByExample.HasDispersionPoint (sp79)) :=
  propLogic1 _ _ fact901 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : TopologyByExample.StronglyConnectedSpace (sp79) :=
  propLogic49 _ _ _ Shared02.fact294 Shared01.fact955 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp79)) :=
  have _h2174 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2175 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact320 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : ¬(TotallyDisconnectedSpace (sp79)) :=
  have _h2178 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2179 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact319 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : ¬(TotallySeparatedSpace (sp79)) :=
  have _h2182 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2183 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact321 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : ¬(ZeroDimensionalSpace (sp79)) :=
  have _h2186 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2187 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact323 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : ¬(TopologyByExample.ScatteredSpace (sp79)) :=
  have _h2190 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2191 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact316 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(DiscreteTopology (sp79)) :=
  have _h2194 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic28 _ _ Shared02.fact302 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(TopologicalSpace.MetrizableSpace (sp79)) :=
  have _h2197 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2198 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact309 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp79)) :=
  have _h2201 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2202 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact291 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : ¬(TopologyByExample.CountablyMetacompactSpace (sp79)) :=
  have _h2205 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic28 _ _ Shared02.fact284 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : ¬(CompactSpace (sp79)) :=
  have _h2208 : Nonempty TopologyByExample.Gao.Space := condition10
  have _h2209 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic68 _ _ _ Shared02.fact287 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(ParacompactSpace (sp79)) :=
  have _h2212 : Nonempty (Topology.WithUpper ℝ) := condition884
  propLogic28 _ _ Shared02.fact311 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : T0Space (sp75) :=
  propLogic26 _ _ Shared03.fact182 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(T1Space (sp75)) :=
  have _h2217 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(T2Space (sp75)) :=
  have _h2220 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : ¬(T25Space (sp75)) :=
  propLogic1 _ _ fact917 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp75)) :=
  propLogic0 _ _ fact918 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : ¬(RegularSpace (sp75)) :=
  have _h2227 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(CompletelyRegularSpace (sp75)) :=
  propLogic0 _ _ fact920 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : PreirreducibleSpace (sp75) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : TopologyByExample.StronglyConnectedSpace (sp75) :=
  propLogic4 _ _ fact922 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.HalfDisc) :=
  propLogic1 _ _ Shared03.fact166 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : ¬(TopologyByExample.UltraconnectedSpace (sp75)) :=
  propLogic23 _ _ fact924 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : ¬(NormalSpace (sp75)) :=
  propLogic8 _ _ _ fact923 fact925 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp75)))

private theorem fact927 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.HalfDisc) :=
  propLogic1 _ _ Shared03.fact167 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X :=
    (TopologyByExample.HalfDisc)))

private theorem fact928 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp75)) :=
  propLogic23 _ _ fact927 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : ¬(CompletelyNormalSpace (sp75)) :=
  propLogic2 _ _ _ fact922 fact928 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(PerfectlyNormalSpace (sp75)) :=
  have _h2248 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : TopologyByExample.PathPreconnectedSpace (sp75) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : PreconnectedSpace (sp75) :=
  propLogic3 _ _ fact931 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(TopologyByExample.ArcConnectedSpace (sp75)) :=
  have _h2255 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : LocallyPathConnectedSpace (sp75) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : LocallyConnectedSpace (sp75) :=
  propLogic3 _ _ fact934 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp75)) :=
  have _h2262 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(TopologyByExample.BiconnectedSpace (sp75)) :=
  propLogic223 _ _ _ Shared03.fact169 Shared03.fact157
    («conditional_rule.closed-extension-biconnected-reflection» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic62 _ _ Shared03.fact183 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp75)) :=
  propLogic1 _ _ fact916 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : ¬(TotallyDisconnectedSpace (sp75)) :=
  have _h2271 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : ¬(TotallySeparatedSpace (sp75)) :=
  have _h2274 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : ¬(ZeroDimensionalSpace (sp75)) :=
  have _h2277 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  propLogic23 _ _ Shared03.fact181 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(WeaklyLocallyCompactSpace TopologyByExample.HalfDisc) :=
  propLogic27 _ _ _ Shared03.fact152 Shared03.fact162 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.HalfDisc)))

private theorem fact945 : ¬(WeaklyLocallyCompactSpace (sp75)) :=
  propLogic23 _ _ fact944 («conditional_rule.closed-extension-weakly-locally-compact» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(DiscreteTopology (sp75)) :=
  propLogic0 _ _ fact945 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : ¬(TopologicalSpace.MetrizableSpace (sp75)) :=
  propLogic0 _ _ fact917 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  propLogic0 _ _ fact947 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp75)))

private theorem fact949 : TopologyByExample.HasIsolatedPoint (sp75) :=
  propLogic25 _ («conditional_rule.closed-extension-isolated-point» (X :=
    (TopologyByExample.HalfDisc)))

private theorem fact950 : ¬ IsMeagre (Set.univ : Set (sp75)) :=
  propLogic4 _ _ fact949 (fun _ ↦ «conditional_rule.isolated-point-implies-second-category» (X :=
    (sp75)))

private theorem fact951 : ¬(CountablyCompactSpace (sp75)) :=
  propLogic23 _ _ Shared03.fact159 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : ¬(TopologyByExample.CountablyMetacompactSpace (sp75)) :=
  propLogic75 _ _ _ _ fact950 fact922 fact951 (fun h1 _ _ ↦
    «conditional_rule.nonmeagre-hyperconnected-countably-metacompact-implies-countably-compact» (X
    := (sp75)) (h1 := h1))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(CompactSpace (sp75)) :=
  propLogic23 _ _ Shared03.fact160 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(TopologyByExample.CountablyParacompactSpace (sp75)) :=
  propLogic39 _ _ _ fact922 fact951 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(ParacompactSpace (sp75)) :=
  propLogic1 _ _ fact954 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : T0Space (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact248 Shared03.fact291
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : T1Space (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact230 Shared03.fact271
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ¬(T2Space (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact267
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(T25Space (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact283
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact249
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(RegularSpace (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact292
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact250
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : ¬(NormalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact246
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(CompletelyNormalSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact247
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact240
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : PreconnectedSpace (sp11) :=
  propLogic70 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact225 Shared03.fact280
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : TopologyByExample.PathPreconnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact256 Shared03.fact289
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y
    := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : TopologyByExample.ArcConnectedSpace (sp11) :=
  propLogic70 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact229 Shared03.fact264
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y
    := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : LocallyConnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact231 Shared03.fact288
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : LocallyPathConnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact227 Shared03.fact285
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact277
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition972 : Nontrivial TopologyByExample.HewittStarDoubledCircle := by
  have h2338 : Nontrivial TopologyByExample.HewittStarDoubledCircle := inferInstance
  exact h2338

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  have _h2339 : Nontrivial TopologyByExample.HewittStarDoubledCircle := condition972
  propLogic69 _ _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact225 Shared03.fact280
    Shared03.fact254 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact973 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : TopologyByExample.StronglyConnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact224 Shared03.fact270
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact258
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact261
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact263
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact259
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(DiscreteTopology (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact241
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact242
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : ¬(TopologyByExample.CountablyMetacompactSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(CompactSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact238
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : ¬(ParacompactSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact273 Shared03.fact255
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : ¬(T0Space (sp66)) :=
  have _h2368 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2369 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : ¬(T1Space (sp66)) :=
  have _h2372 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2373 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(T2Space (sp66)) :=
  have _h2376 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2377 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(T25Space (sp66)) :=
  have _h2380 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2381 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp66)) :=
  have _h2384 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2385 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact249 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : RegularSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact257 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(CompletelyRegularSpace (sp66)) :=
  have _h2390 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2391 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact250 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(NormalSpace (sp66)) :=
  have _h2394 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact246 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(CompletelyNormalSpace (sp66)) :=
  have _h2397 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact247 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(PerfectlyNormalSpace (sp66)) :=
  have _h2400 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact240 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : PreconnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact225 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : TopologyByExample.PathPreconnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact256 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : TopologyByExample.ArcConnectedSpace (sp66) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared03.fact229 Shared03.fact260
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : LocallyConnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact231 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : LocallyPathConnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact227 Shared03.fact630 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : TopologyByExample.LocallyArcConnectedSpace (sp66) :=
  have _h2413 : Nontrivial TopologyByExample.HewittCondensedRudinArc := condition502
  propLogic131 _ _ _ _ Shared03.fact229 Shared03.fact228 Shared03.fact596
    («conditional_rule.product-locally-arc-connected-indiscrete» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic167 _ _ _ Shared03.fact232 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic1 _ _ fact1003 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : TopologyByExample.StronglyConnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact224 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  have _h2422 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2423 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact260 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(TotallyDisconnectedSpace (sp66)) :=
  have _h2426 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2427 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact258 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(TotallySeparatedSpace (sp66)) :=
  have _h2430 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2431 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact261 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(ZeroDimensionalSpace (sp66)) :=
  have _h2434 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2435 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact263 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  have _h2438 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2439 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact259 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(DiscreteTopology (sp66)) :=
  have _h2442 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact251 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  have _h2445 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2446 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact241 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  have _h2449 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2450 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact242 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(TopologyByExample.CountablyMetacompactSpace (sp66)) :=
  have _h2453 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact235 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(CompactSpace (sp66)) :=
  have _h2456 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition307
  have _h2457 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact238 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : ¬(ParacompactSpace (sp66)) :=
  have _h2460 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact255 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : T0Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact330 Shared02.fact1077
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : T1Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact329 Shared02.fact1069
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : T2Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact356 Shared02.fact1059
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : T25Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact355 Shared02.fact1095
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact332
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : RegularSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact328 Shared02.fact1089
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact333
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(NormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact341
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact342
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact352
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : PreconnectedSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact337 Shared02.fact1072
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(TopologyByExample.PathPreconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact326
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact327
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : LocallyConnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact336 Shared02.fact1086
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact338
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact348
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.RudinBernsteinSpace)))

private theorem condition1033 : Nontrivial TopologyByExample.RudinBernsteinSpace := by
  have h2495 : Nontrivial TopologyByExample.RudinBernsteinSpace := inferInstance
  exact h2495

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  have _h2496 : Nontrivial TopologyByExample.RudinBernsteinSpace := condition1033
  propLogic69 _ _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact337 Shared02.fact1072
    Shared02.fact347 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic1 _ _ fact1034 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact1093
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : TopologyByExample.TotallyPathDisconnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact324 Shared02.fact1083
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact353
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.RudinBernsteinSpace)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard05
