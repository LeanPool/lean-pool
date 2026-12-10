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
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KModifiedHewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.KModifiedHewittCorkscrew
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KhalimskySequenceInterval
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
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

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard07

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.KModifiedHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := (TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := (TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bouquet) (TopologyByExample.OpenExtension (ℚ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KhalimskyOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := (TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := (TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := (TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := (TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := (TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := (TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.OpenExtension ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := (TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := (TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := (ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (Bool) ⊕ (TopologyByExample.KModifiedHewittBernsteinTPD.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := TopologyByExample.UniformCone (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp76 := (Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp77 := (WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp78 := (WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp79 := (TopologyByExample.IrregularLattice) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp80 := ℕ → (TopologyByExample.KhalimskyOmegaOne)

private theorem fact0 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

private theorem fact1 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic47 _ _ Shared01.fact679 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : ¬(T0Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact1 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact3 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic1 _ _ fact1 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(T1Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact3 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact5 : WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X :=
    (TopologyByExample.InterlockingInterval)))

private theorem fact6 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) :=
  propLogic45 _ _ _ Shared01.fact679 fact5
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

private theorem fact7 : ¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic46 _ _ _ Shared01.fact679 Shared01.fact690
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

private theorem fact8 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic39 _ _ _ fact6 fact7 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(T2Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact8 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact10 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic1 _ _ fact8 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact11 : ¬(T25Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact10 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact12 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic0 _ _ fact10 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact0 fact12
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(RegularSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact7 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact15 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic44 _ _ _ Shared01.fact679 Shared01.fact673
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact0 fact15 («conditional_rule.wedge-completely-regular»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact17 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) :=
  propLogic45 _ _ _ Shared01.fact679 Shared01.fact686
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : NormalSpace (sp3) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact0 Shared01.fact387 fact17
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem fact19 : ¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic44 _ _ _ Shared01.fact679 Shared01.fact672
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact0 fact19 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact21 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic46 _ _ _ Shared01.fact679 Shared01.fact689
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact21 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact23 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) :=
  propLogic43 _ _ _ Shared01.fact679 Shared01.fact674
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : PreconnectedSpace (sp3) :=
  propLogic109 _ _ _ _ _ Shared01.fact369 fact0 Shared01.fact370 fact23
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem fact25 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  propLogic45 _ _ _ Shared01.fact679 Shared01.fact688
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact0 Shared01.fact372 fact25
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem fact27 : TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  propLogic43 _ _ _ Shared01.fact679 Shared01.fact666
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : TopologyByExample.ArcConnectedSpace (sp3) :=
  propLogic109 _ _ _ _ _ Shared01.fact369 fact0 Shared01.fact373 fact27
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem fact29 : LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) :=
  propLogic45 _ _ _ Shared01.fact679 Shared01.fact683
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : LocallyConnectedSpace (sp3) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact0 Shared01.fact402 fact29
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem fact31 : LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) :=
  propLogic45 _ _ _ Shared01.fact679 Shared01.fact684
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : LocallyPathConnectedSpace (sp3) :=
  propLogic113 _ _ _ _ _ Shared01.fact369 fact0 Shared01.fact371 fact31
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem fact33 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic47 _ _ Shared01.fact679
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact33
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem fact35 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic24 _ _ Shared01.fact679 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

private theorem fact36 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic1 _ _ fact35 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem condition37 : Nontrivial TopologyByExample.RudinArcSpace := by
  have h76 : Nontrivial TopologyByExample.RudinArcSpace := inferInstance
  exact h76

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  have _h77 : Nontrivial TopologyByExample.RudinArcSpace := condition37
  propLogic110 _ _ _ _ _ _ Shared01.fact369 fact0 Shared01.fact370 fact23 fact36
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact38 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

private theorem fact40 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic47 _ _ Shared01.fact679
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact40 («conditional_rule.wedge-strongly-connected»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact42 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic47 _ _ Shared01.fact679
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact42
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem fact44 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic0 _ _ fact42 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact44
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem fact46 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic1 _ _ fact8 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact46 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact48 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic47 _ _ Shared01.fact679 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact48 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact50 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic0 _ _ fact1 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact50 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact52 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) :=
  propLogic0 _ _ fact48 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(DiscreteTopology (sp3)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact0 fact52 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact54 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic0 _ _ fact7 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared01.fact369 fact0 fact54 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

private theorem fact56 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic0 _ _ fact54 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared01.fact369 fact0 fact56
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(TopologyByExample.CountablyMetacompactSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared01.fact369 fact0 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(CompactSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared01.fact369 fact0 Shared01.fact379 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(ParacompactSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared01.fact369 fact0 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))

private theorem fact61 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

private theorem fact62 : ¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))) :=
  propLogic149 _ _ _ _ _ Shared00.fact748 Shared02.fact384 Shared00.fact757
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : ¬(T0Space (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact61 fact62 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))

private theorem fact64 : ¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))) :=
  propLogic149 _ _ _ _ _ Shared00.fact748 Shared02.fact384 Shared00.fact758
    («conditional_rule.wedge-t1» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(T1Space (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact61 fact64 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))

private theorem fact66 : ¬(TopologyByExample.SoberSpace (ℕ →
    (TopologyByExample.InterlockingInterval))) :=
  propLogic0 _ _ Shared01.fact168 (fun _ ↦ «conditional_rule.sober-implies-t0» (X := (ℕ →
    (TopologyByExample.InterlockingInterval))))

private theorem fact67 : ¬(TopologyByExample.SoberSpace (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic23 _ _ fact66 («conditional_rule.open-extension-sober» (X := (ℕ →
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : ¬(T2Space (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic1 _ _ fact67 (fun _ ↦ «conditional_rule.t2-implies-sober» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))))

private theorem fact69 : ¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))) :=
  propLogic149 _ _ _ _ _ Shared00.fact748 Shared02.fact384 fact68 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(T2Space (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact61 fact69 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))

private theorem fact71 : ¬(T25Space (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic1 _ _ fact68 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))) :=
  propLogic149 _ _ _ _ _ Shared00.fact748 Shared02.fact384 fact71 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : ¬(T25Space (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact61 fact72 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))

private theorem fact74 : TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval))) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (ℕ →
    (TopologyByExample.InterlockingInterval))))

private theorem fact75 : PreconnectedSpace (ℕ → (TopologyByExample.InterlockingInterval)) :=
  propLogic14 _ _ Shared01.fact163 («conditional_rule.countable-power-connected» (X :=
    (TopologyByExample.InterlockingInterval)))

private theorem fact76 : ¬(CompletelyNormalSpace (ℕ → (TopologyByExample.InterlockingInterval))) :=
  propLogic32 _ _ Shared01.fact671 («conditional_rule.countable-power-completely-normal» (X :=
    (TopologyByExample.InterlockingInterval)))

private theorem fact77 : ¬(TopologyByExample.BiconnectedSpace (ℕ →
    (TopologyByExample.InterlockingInterval))) :=
  propLogic196 _ _ _ Shared01.fact168 fact76 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (ℕ →
    (TopologyByExample.InterlockingInterval))) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension (ℕ
    → (TopologyByExample.InterlockingInterval)))) :=
  propLogic223 _ _ _ fact75 fact77 («conditional_rule.open-extension-biconnected-reflection» (X :=
    (ℕ → (TopologyByExample.InterlockingInterval))))

private theorem fact79 : ¬(Subsingleton (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic1 _ _ fact78 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))))

private theorem fact80 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) :=
  propLogic12 _ _ _ fact74 fact79 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))))

private theorem fact81 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))) :=
  propLogic111 _ _ _ _ _ Shared00.fact748 Shared02.fact384 fact80
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic192 _ _ _ _ _ Shared01.fact369 fact61 fact81
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

private theorem fact83 : PreirreducibleSpace (ℕ → (TopologyByExample.InterlockingInterval)) :=
  propLogic14 _ _ Shared01.fact160 («conditional_rule.countable-power-hyperconnected» (X :=
    (TopologyByExample.InterlockingInterval)))

private theorem fact84 : ExtremallyDisconnected (ℕ → (TopologyByExample.InterlockingInterval)) :=
  propLogic3 _ _ fact83 (fun _ ↦ «conditional_rule.hyperconnected-implies-extremally-disconnected»
    (X := (ℕ → (TopologyByExample.InterlockingInterval))))

private theorem fact85 : ¬(ZeroDimensionalSpace (ℕ → (TopologyByExample.InterlockingInterval))) :=
  propLogic13 _ _ Shared00.fact489 («conditional_rule.countable-power-zero-dimensional» (X :=
    (TopologyByExample.InterlockingInterval)))

private theorem fact86 : ¬(TopologyByExample.SemiregularSpace (ℕ →
    (TopologyByExample.InterlockingInterval))) :=
  propLogic11 _ _ _ fact84 fact85 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-semiregular-implies-zero-dimensional» (X := (ℕ →
    (TopologyByExample.InterlockingInterval))))

private theorem fact87 : ¬(TopologyByExample.SemiregularSpace (TopologyByExample.OpenExtension (ℕ
    → (TopologyByExample.InterlockingInterval)))) :=
  propLogic28 _ _ fact86 («conditional_rule.open-extension-semiregular-subspace» (X := (ℕ →
    (TopologyByExample.InterlockingInterval))))

private theorem fact88 : ¬(RegularSpace (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic0 _ _ fact87 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))))

private theorem fact89 : ¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))) :=
  propLogic149 _ _ _ _ _ Shared00.fact748 Shared02.fact384 fact88 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(RegularSpace (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact61 fact89 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))

private theorem fact91 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) :=
  propLogic0 _ _ fact88 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))))

private theorem fact92 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))) :=
  propLogic111 _ _ _ _ _ Shared00.fact748 Shared02.fact384 fact91
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic192 _ _ _ _ _ Shared01.fact369 fact61 fact92
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

private theorem fact94 : NormalSpace (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (ℕ →
    (TopologyByExample.InterlockingInterval))))

private theorem fact95 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube)) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 Shared02.fact384 fact94 Shared00.fact260
    («conditional_rule.wedge-normal» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : NormalSpace (sp0) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact387 fact95
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact381
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact382
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube)) :=
  propLogic109 _ _ _ _ _ Shared00.fact748 Shared02.fact384 Shared00.fact747 Shared00.fact245
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : PreconnectedSpace (sp0) :=
  propLogic185 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact370 fact99
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

private theorem fact101 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube)) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 Shared02.fact384 Shared00.fact755 Shared00.fact244
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact372 fact101
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube)) :=
  propLogic109 _ _ _ _ _ Shared00.fact748 Shared02.fact384 Shared00.fact746 Shared02.fact385
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : TopologyByExample.ArcConnectedSpace (sp0) :=
  propLogic185 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact373 fact103
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

private theorem fact105 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube)) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 Shared02.fact384 Shared00.fact752 Shared02.fact392
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : LocallyConnectedSpace (sp0) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact402 fact105
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

private theorem fact107 : LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube)) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 Shared02.fact384 Shared00.fact754 Shared02.fact391
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : LocallyPathConnectedSpace (sp0) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact371 fact107
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

private theorem fact109 : TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube)) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 Shared02.fact384 Shared00.fact750 Shared02.fact390
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : TopologyByExample.LocallyArcConnectedSpace (sp0) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact994 fact109
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

private theorem fact111 : ¬(TotallyDisconnectedSpace (ℕ →
    (TopologyByExample.InterlockingInterval))) :=
  propLogic13 _ _ Shared01.fact680 («conditional_rule.countable-power-totally-disconnected» (X :=
    (TopologyByExample.InterlockingInterval)))

private theorem fact112 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval)))) :=
  propLogic62 _ _ fact111 («conditional_rule.open-extension-dispersion-point» (X := (ℕ →
    (TopologyByExample.InterlockingInterval))))

private theorem condition113 : Nontrivial TopologyByExample.ContinuumCube := by
  have h230 : Nontrivial TopologyByExample.ContinuumCube := inferInstance
  exact h230

private theorem fact114 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))) :=
  have _h231 : Nontrivial TopologyByExample.ContinuumCube := condition113
  propLogic110 _ _ _ _ _ _ Shared00.fact748 Shared02.fact384 Shared00.fact747 Shared00.fact245
    fact112 («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))) :=
  propLogic1 _ _ fact114 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  have _h234 : Nontrivial TopologyByExample.RudinArcSpace := condition37
  propLogic110 _ _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact370 fact99 fact115
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic1 _ _ fact116 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact997
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact999
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact998
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact1000
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact1002
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact995
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(DiscreteTopology (sp0)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact989
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact986
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact987
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(CompactSpace (sp0)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact379 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : ¬(ParacompactSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact61 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : T2Space TopologyByExample.Balogh.Bouquet := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : T1Space TopologyByExample.Balogh.Bouquet :=
  propLogic3 _ _ fact130 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.Balogh.Bouquet)))

private theorem condition132 : Nonempty TopologyByExample.Balogh.Bouquet := by
  have h266 : Nonempty TopologyByExample.Balogh.Bouquet := inferInstance
  exact h266

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : TopologyByExample.HasClosedPoint TopologyByExample.Balogh.Bouquet :=
  have _h267 : Nonempty TopologyByExample.Balogh.Bouquet := condition132
  propLogic3 _ _ fact131 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : T0Space TopologyByExample.Balogh.Bouquet :=
  propLogic3 _ _ fact131 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : T0Space (sp33) :=
  propLogic123 _ _ _ _ _ fact133 Shared00.fact877 fact134 Shared00.fact906
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : ¬(T1Space (sp33)) :=
  propLogic125 _ _ _ _ _ fact133 Shared00.fact877 Shared00.fact907 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.Balogh.Bouquet)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : ¬(T2Space (sp33)) :=
  propLogic125 _ _ _ _ _ fact133 Shared00.fact877 Shared00.fact908 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.Balogh.Bouquet)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(T25Space (sp33)) :=
  propLogic125 _ _ _ _ _ fact133 Shared00.fact877 Shared00.fact913
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  propLogic122 _ _ _ _ _ fact133 Shared00.fact877 Shared00.fact876
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Bouquet)) (Y
    := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : ¬(RegularSpace (sp33)) :=
  propLogic125 _ _ _ _ _ fact133 Shared00.fact877 Shared00.fact901
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic122 _ _ _ _ _ fact133 Shared00.fact877 Shared00.fact873
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : CompletelyNormalSpace TopologyByExample.Balogh.Bouquet := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : NormalSpace TopologyByExample.Balogh.Bouquet :=
  propLogic4 _ _ fact142 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : NormalSpace (sp33) :=
  propLogic123 _ _ _ _ _ fact133 Shared00.fact877 fact143 Shared00.fact898
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : CompletelyNormalSpace (sp33) :=
  propLogic121 _ _ _ _ _ fact133 Shared00.fact877 fact142 Shared00.fact872
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Balogh.Bouquet) := TopologyByExample.Balogh.not_countablyMetacompactBouquet

private theorem fact147 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.Balogh.Bouquet) :=
  propLogic1 _ _ fact146 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(PerfectlyNormalSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic1 _ _ fact147 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact148
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : TopologyByExample.HasDispersionPoint TopologyByExample.Balogh.Bouquet :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : TopologyByExample.BiconnectedSpace TopologyByExample.Balogh.Bouquet :=
  propLogic3 _ _ fact150 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : PreconnectedSpace TopologyByExample.Balogh.Bouquet :=
  propLogic4 _ _ fact151 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : PreconnectedSpace (sp33) :=
  propLogic121 _ _ _ _ _ fact133 Shared00.fact877 fact152 Shared00.fact874
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

private theorem fact154 : R0Space TopologyByExample.Balogh.Bouquet :=
  propLogic3 _ _ fact131 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : CompletelyRegularSpace TopologyByExample.Balogh.Bouquet :=
  propLogic5 _ _ _ fact143 fact154 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(IndiscreteTopology TopologyByExample.Balogh.Bouquet) :=
  propLogic0 _ _ fact148 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.Balogh.Bouquet) :=
  propLogic48 _ _ _ fact155 fact156 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Balogh.Bouquet) :=
  propLogic11 _ _ _ fact151 fact157 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact158 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.Balogh.Bouquet)) (Y := (TopologyByExample.OpenExtension (ℚ))))

private theorem fact160 : ¬(TopologyByExample.FullyT4Space TopologyByExample.Balogh.Bouquet) :=
  propLogic1 _ _ fact147 (fun _ ↦ «conditional_rule.fully-t4-implies-countably-paracompact» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(DiscreteTopology TopologyByExample.Balogh.Bouquet) :=
  propLogic0 _ _ fact160 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(Subsingleton TopologyByExample.Balogh.Bouquet) :=
  propLogic1 _ _ fact161 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic12 _ _ _ fact151 fact162 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic150 _ _ _ _ _ fact133 Shared00.fact877 fact163 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.Balogh.Bouquet)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(LocallyConnectedSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic88 _ _ _ _ _ fact134 fact143 fact150 fact146 (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-countably-metacompact»
    (X := (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(LocallyConnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact165
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : ¬(LocallyPathConnectedSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic1 _ _ fact165 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact167
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Balogh.Bouquet)) (Y
    := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.Balogh.Bouquet) :=
  propLogic9 _ _ _ fact151 fact161 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact169
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : TopologyByExample.HasDispersionPoint (sp33) :=
  propLogic198 _ _ _ _ _ _ _ fact133 Shared00.fact877 fact131 Shared00.fact912 fact150
    Shared00.fact887 («conditional_rule.wedge-dispersion-t1-ultra» (X :=
    (TopologyByExample.Balogh.Bouquet)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : TopologyByExample.BiconnectedSpace (sp33) :=
  propLogic3 _ _ fact171 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact157
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic125 _ _ _ _ _ fact133 Shared00.fact877 Shared00.fact910
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Bouquet))
    (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(TotallyDisconnectedSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic9 _ _ _ fact152 fact161 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact175
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(TotallySeparatedSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic1 _ _ fact175 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact177
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(ZeroDimensionalSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic9 _ _ _ fact152 fact156 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact179
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic8 _ _ _ fact131 fact175 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact181 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.Balogh.Bouquet)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(DiscreteTopology (sp33)) :=
  propLogic150 _ _ _ _ _ fact133 Shared00.fact877 fact161 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.Balogh.Bouquet)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic0 _ _ fact148 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact184 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.Balogh.Bouquet)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Balogh.Bouquet) :=
  propLogic0 _ _ fact184 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic150 _ _ _ _ _ fact133 Shared00.fact877 fact186
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(TopologyByExample.CountablyMetacompactSpace (sp33)) :=
  propLogic150 _ _ _ _ _ fact133 Shared00.fact877 fact146
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Balogh.Bouquet)) (Y :=
    (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(TopologyByExample.MetacompactSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic1 _ _ fact146 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (TopologyByExample.Balogh.Bouquet)))

private theorem fact190 : ¬(SigmaCompactSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic39 _ _ _ fact130 fact189 (fun _ _ ↦
    «conditional_rule.sigma-compact-t2-implies-metacompact» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(CompactSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic0 _ _ fact190 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(CompactSpace (sp33)) :=
  propLogic150 _ _ _ _ _ fact133 Shared00.fact877 fact191 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.Balogh.Bouquet)) (Y := (TopologyByExample.OpenExtension (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(ParacompactSpace TopologyByExample.Balogh.Bouquet) :=
  propLogic1 _ _ fact147 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : ¬(ParacompactSpace (sp33)) :=
  propLogic124 _ _ _ _ _ fact133 Shared00.fact877 fact193 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.Balogh.Bouquet)) (Y := (TopologyByExample.OpenExtension (ℚ))))

private theorem fact195 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
  propLogic113 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared03.fact248 Shared03.fact741
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : T0Space (sp2) :=
  propLogic72 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact195 Shared03.fact1216
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
  propLogic113 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared03.fact230 Shared03.fact735
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : T1Space (sp2) :=
  propLogic72 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact197 Shared03.fact1200
    («conditional_rule.wedge-t1» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

private theorem fact199 : T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
  propLogic113 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared03.fact226 Shared03.fact734
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : T2Space (sp2) :=
  propLogic72 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact199 Shared03.fact1199
    («conditional_rule.wedge-t2» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
  propLogic113 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared03.fact262 Shared01.fact274
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : T25Space (sp2) :=
  propLogic72 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact201 Shared03.fact1198
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(RegularSpace TopologyByExample.KModifiedHewittCorkscrew.Space) :=
    TopologyByExample.KModifiedHewittCorkscrew.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic0 _ _ fact203 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(DiscreteTopology TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic0 _ _ fact204 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(Subsingleton TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic1 _ _ fact205 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic12 _ _ _ Shared03.fact1203 fact206 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic71 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact207
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(RegularSpace (sp2)) :=
  propLogic74 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact203
    («conditional_rule.wedge-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(CompletelyRegularSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic0 _ _ fact203 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic71 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact210
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : R0Space TopologyByExample.KModifiedHewittCorkscrew.Space :=
  propLogic3 _ _ Shared03.fact1200 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(NormalSpace TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic39 _ _ _ fact212 fact210 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : ¬(NormalSpace (sp2)) :=
  propLogic74 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact213
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(CompletelyNormalSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic0 _ _ fact213 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(CompletelyNormalSpace (sp2)) :=
  propLogic71 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact215
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : ¬(PerfectlyNormalSpace TopologyByExample.KModifiedHewittCorkscrew.Space)
    :=
  propLogic1 _ _ fact215 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic74 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact217
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : PreconnectedSpace (sp2) :=
  propLogic70 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 Shared01.fact1142 Shared03.fact1204
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic72 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 Shared01.fact1150 Shared03.fact1206
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : TopologyByExample.ArcConnectedSpace (sp2) :=
  propLogic70 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 Shared01.fact1134 Shared03.fact1207
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(LocallyConnectedSpace (sp2)) :=
  propLogic73 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 Shared01.fact1147
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic73 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 Shared01.fact1148
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

private theorem fact224 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) :=
  propLogic112 _ _ _ _ _ Shared03.fact253 Shared03.fact737 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic73 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact224
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition226 : Nontrivial TopologyByExample.KModifiedHewittCorkscrew.Space := by
  have h445 : Nontrivial TopologyByExample.KModifiedHewittCorkscrew.Space := inferInstance
  exact h445

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  have _h446 : Nontrivial TopologyByExample.KModifiedHewittCorkscrew.Space := condition226
  propLogic69 _ _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 Shared01.fact1142 Shared03.fact1204
    Shared01.fact1146 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact227 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : TopologyByExample.StronglyConnectedSpace (sp2) :=
  propLogic72 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 Shared01.fact1153 Shared03.fact1203
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic10 _ _ _ Shared03.fact1205 fact205 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic74 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact230
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : ¬(TotallyDisconnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic9 _ _ _ Shared03.fact1204 fact205 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic74 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact232
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(TotallySeparatedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic1 _ _ fact232 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic74 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact234
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(ZeroDimensionalSpace TopologyByExample.KModifiedHewittCorkscrew.Space)
    :=
  propLogic1 _ _ fact210 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic74 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact236
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space :=
  propLogic49 _ _ _ Shared03.fact1199 Shared03.fact1205 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic27 _ _ _ fact238 fact205 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic74 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact239
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(DiscreteTopology (sp2)) :=
  propLogic71 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact205
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic74 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact204
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic0 _ _ fact204 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact244 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic71 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact243
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(TopologyByExample.CountablyMetacompactSpace (sp2)) :=
  propLogic114 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 Shared01.fact1144
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

private theorem fact246 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic27 _ _ _ Shared03.fact1199 fact203 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(CompactSpace TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic0 _ _ fact246 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(CompactSpace (sp2)) :=
  propLogic71 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact247
    («conditional_rule.wedge-compact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : ¬(ParacompactSpace TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic39 _ _ _ Shared03.fact1199 fact213 (fun _ _ ↦
    «conditional_rule.paracompact-t2-implies-normal» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(ParacompactSpace (sp2)) :=
  propLogic74 _ _ _ _ _ Shared01.fact1145 Shared03.fact1202 fact249
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : T0Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact314 Shared03.fact1216
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : T1Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact313 Shared03.fact1200
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : T2Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact329 Shared03.fact1199
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : T25Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact328 Shared03.fact1198
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact315
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(RegularSpace (sp13)) :=
  propLogic74 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 fact203
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact316
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : ¬(NormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact311
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact312
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact322
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : PreconnectedSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact307 Shared03.fact1204
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : ¬(TopologyByExample.PathPreconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact299
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact300
    («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : LocallyConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact305 Shared03.fact1212
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact308
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact321
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  have _h527 : Nontrivial TopologyByExample.KModifiedHewittCorkscrew.Space := condition226
  propLogic69 _ _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact307 Shared03.fact1204
    Shared03.fact320 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic1 _ _ fact267 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : TopologyByExample.StronglyConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact306 Shared03.fact1203
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic74 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 fact230
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact326
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact330
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact331
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact327
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(DiscreteTopology (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact317
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact323
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact309
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(TopologyByExample.CountablyMetacompactSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact301
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(CompactSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact304
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(ParacompactSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared03.fact1202 Shared03.fact324
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : T0Space (sp1) :=
  propLogic72 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact1217 Shared03.fact219
    («conditional_rule.wedge-t0» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : T1Space (sp1) :=
  propLogic72 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact1218 Shared03.fact209
    («conditional_rule.wedge-t1» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : T2Space (sp1) :=
  propLogic72 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact1219 Shared03.fact187
    («conditional_rule.wedge-t2» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : T25Space (sp21) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact262 Shared03.fact1198
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : T25Space (sp1) :=
  propLogic72 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 fact284 Shared03.fact223
    («conditional_rule.wedge-urysohn» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact208
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : ¬(RegularSpace (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 fact203
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(RegularSpace (sp1)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 fact287
    («conditional_rule.wedge-regular» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(CompletelyRegularSpace (sp1)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact194
    («conditional_rule.wedge-completely-regular» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(NormalSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact201
    («conditional_rule.wedge-normal» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(CompletelyNormalSpace (sp1)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact202
    («conditional_rule.wedge-completely-normal» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact217
    («conditional_rule.wedge-perfectly-normal» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : PreconnectedSpace (sp1) :=
  propLogic70 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact1209 Shared03.fact203
    («conditional_rule.wedge-connected» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic72 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact1214 Shared03.fact188
    («conditional_rule.wedge-path-connected» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : TopologyByExample.ArcConnectedSpace (sp1) :=
  propLogic70 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact1208 Shared03.fact189
    («conditional_rule.wedge-arc-connected» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : LocallyConnectedSpace (sp1) :=
  propLogic72 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact1213 Shared03.fact197
    («conditional_rule.wedge-locally-connected» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  have _h594 : Nontrivial TopologyByExample.KModifiedHewittCorkscrew.Space := condition226
  propLogic69 _ _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact225 Shared03.fact1204
    Shared03.fact254 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact299 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

private theorem condition301 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := by
  have h597 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := inferInstance
  exact h597

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact302 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  have _h598 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := condition301
  propLogic69 _ _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact1209 Shared03.fact203
    fact300 («conditional_rule.wedge-not-biconnected-left» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact302 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : TopologyByExample.StronglyConnectedSpace (sp1) :=
  propLogic72 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact1215 Shared03.fact191
    («conditional_rule.wedge-strongly-connected» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact220
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact221
    («conditional_rule.wedge-totally-disconnected» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact222
    («conditional_rule.wedge-totally-separated» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact205
    («conditional_rule.wedge-zero-dimensional» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact218
    («conditional_rule.wedge-scattered» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(DiscreteTopology (sp1)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact206
    («conditional_rule.wedge-discrete» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact215
    («conditional_rule.wedge-metrizable» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact198
    («conditional_rule.wedge-completely-metrizable» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(TopologyByExample.CountablyMetacompactSpace (sp1)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact1210
    («conditional_rule.wedge-countably-metacompact» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(CompactSpace (sp1)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact196
    («conditional_rule.wedge-compact» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(ParacompactSpace (sp1)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1211 Shared03.fact211 Shared03.fact216
    («conditional_rule.wedge-paracompact» (X := (sp21)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact249
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact250
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : ¬(NormalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact246
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact247
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact240
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : LocallyPathConnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact227 Shared03.fact1205
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : TopologyByExample.LocallyArcConnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact228 fact238
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact258
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact261
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact263
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact259
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(DiscreteTopology (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact241
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact330 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact242
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : ¬(CompactSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact238
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(ParacompactSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared03.fact1202 Shared03.fact255
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : TopologyByExample.HasClosedPoint (sp68) :=
  propLogic25 _ («conditional_rule.pathless-cone-has-closed-point» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : T0Space (sp68) :=
  propLogic105 _ _ Shared03.fact512 («conditional_rule.pathless-cone-t0» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : T0Space (sp7) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 fact333 Shared02.fact1115 fact334
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : T1Space (sp68) :=
  propLogic105 _ _ Shared03.fact513 («conditional_rule.pathless-cone-t1» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : T1Space (sp7) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 fact333 Shared02.fact1105 fact336
    («conditional_rule.wedge-t1» (X := (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : T2Space (sp68) :=
  propLogic4 _ _ Shared03.fact490 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : T2Space (sp7) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 fact333 Shared02.fact1097 fact338
    («conditional_rule.wedge-t2» (X := (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : T25Space (sp68) :=
  propLogic105 _ _ Shared03.fact514 («conditional_rule.pathless-cone-urysohn» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : T25Space (sp7) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 fact333 Shared02.fact1131 fact340
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : TopologyByExample.FunctionallyHausdorffSpace (sp68) :=
  propLogic105 _ _ Shared03.fact506 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : TopologyByExample.FunctionallyHausdorffSpace (sp7) :=
  propLogic109 _ _ _ _ _ Shared02.fact1118 fact333 Shared02.fact1116 fact342
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RudinDowker.Space))
    (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(RegularSpace (sp68)) :=
  propLogic107 _ _ Shared03.fact486 («conditional_rule.pathless-cone-regular» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(RegularSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact344 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(CompletelyRegularSpace (sp68)) :=
  propLogic32 _ _ Shared03.fact495 («conditional_rule.pathless-cone-completely-regular-reflection»
    (X := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 fact333 fact346
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : ¬(NormalSpace (sp68)) :=
  propLogic32 _ _ Shared03.fact504 («conditional_rule.pathless-cone-normal-reflection» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(NormalSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact348 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : ¬(CompletelyNormalSpace (sp68)) :=
  propLogic32 _ _ Shared03.fact498 («conditional_rule.pathless-cone-completely-normal-reflection»
    (X := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : ¬(CompletelyNormalSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 fact333 fact350
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(PerfectlyNormalSpace (sp68)) :=
  propLogic32 _ _ Shared03.fact511 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X
    := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact352
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : ¬(PreconnectedSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared02.fact1118 fact333 Shared02.fact1112
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : TopologyByExample.TotallyPathDisconnectedSpace (sp68) :=
  propLogic4 _ _ Shared03.fact509 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition356 : Nonempty TopologyByExample.IrregularLattice := by
  have h710 : Nonempty TopologyByExample.IrregularLattice :=
    ⟨TopologyByExample.IrregularLattice.corner⟩
  exact h710

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  have _h711 : Nonempty TopologyByExample.IrregularLattice := condition356
  propLogic24 _ _ Shared03.fact490 («conditional_rule.pathless-cone-not-biconnected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : ¬(Subsingleton (sp68)) :=
  propLogic1 _ _ fact357 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(TopologyByExample.PathPreconnectedSpace (sp68)) :=
  propLogic2 _ _ _ fact355 fact358 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(TopologyByExample.PathPreconnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact359 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(TopologyByExample.ArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact359 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 fact333 fact361 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(LocallyConnectedSpace (sp68)) :=
  propLogic32 _ _ Shared03.fact508 («conditional_rule.pathless-cone-locally-connected-reflection»
    (X := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(LocallyConnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact363
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(LocallyPathConnectedSpace (sp68)) :=
  propLogic1 _ _ fact363 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(LocallyPathConnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact365
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinDowker.Space))
    (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact365 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact367
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RudinDowker.Space)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  propLogic0 _ _ fact354 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact369 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

private theorem fact371 : ¬(TopologyByExample.PseudocompactSpace (sp68)) :=
  propLogic32 _ _ Shared03.fact482 («conditional_rule.pathless-cone-pseudocompact-reflection» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  propLogic1 _ _ fact371 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact372
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : TopologyByExample.TotallyPathDisconnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 fact333 Shared02.fact1121 fact355
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : PreconnectedSpace (sp68) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact376 : ¬(WeaklyLocallyCompactSpace (sp68)) :=
  propLogic32 _ _ Shared03.fact484
    («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(DiscreteTopology (sp68)) :=
  propLogic0 _ _ fact376 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(TotallyDisconnectedSpace (sp68)) :=
  propLogic9 _ _ _ fact375 fact377 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact378
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RudinDowker.Space)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(TotallySeparatedSpace (sp68)) :=
  propLogic1 _ _ fact378 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact380
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(ZeroDimensionalSpace (sp68)) :=
  propLogic1 _ _ fact346 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact382
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  propLogic8 _ _ _ fact336 fact378 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact384 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(DiscreteTopology (sp7)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 fact333 fact377 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  propLogic0 _ _ fact344 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact387 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  propLogic0 _ _ fact387 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 fact333 fact389
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RudinDowker.Space)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(TopologyByExample.CountablyMetacompactSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared02.fact1118 fact333 Shared02.fact1114
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinDowker.Space)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : ¬(CompactSpace (sp68)) :=
  propLogic13 _ _ Shared03.fact484 («conditional_rule.pathless-cone-compact» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(CompactSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 fact333 fact392 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : ¬(ParacompactSpace (sp68)) :=
  propLogic13 _ _ Shared03.fact503 («conditional_rule.pathless-cone-paracompact» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : ¬(ParacompactSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 fact333 fact394 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.RudinDowker.Space)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
    TopologyByExample.KModifiedHewittBernsteinTPD.totallyPathDisconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : T1Space TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
  propLogic3 _ _ fact396 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : T0Space TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
  propLogic3 _ _ fact397 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : T0Space (sp44) :=
  propLogic138 _ _ _ fact398 Shared02.fact1077 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : T1Space (sp44) :=
  propLogic138 _ _ _ fact397 Shared02.fact1069 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : T25Space TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
    TopologyByExample.KModifiedHewittBernsteinTPD.t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : T2Space TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
  propLogic3 _ _ fact401 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : T2Space (sp44) :=
  propLogic138 _ _ _ fact402 Shared02.fact1059 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : T25Space (sp44) :=
  propLogic138 _ _ _ fact401 Shared02.fact1095 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
    TopologyByExample.KModifiedHewittBernsteinTPD.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(RegularSpace TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
    TopologyByExample.KModifiedHewittBernsteinTPD.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic0 _ _ fact406 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : ¬(DiscreteTopology TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic0 _ _ fact407 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(Subsingleton TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic1 _ _ fact408 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic12 _ _ _ fact405 fact409 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  propLogic100 _ _ _ fact410 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(RegularSpace (sp44)) :=
  propLogic100 _ _ _ fact406 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(CompletelyRegularSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic0 _ _ fact406 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic100 _ _ _ fact413 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

private theorem fact415 : R0Space TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
  propLogic3 _ _ fact397 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : ¬(NormalSpace TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic39 _ _ _ fact415 fact413 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(NormalSpace (sp44)) :=
  propLogic100 _ _ _ fact416 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(CompletelyNormalSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic0 _ _ fact416 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic100 _ _ _ fact418 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(PerfectlyNormalSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic1 _ _ fact418 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic100 _ _ _ fact420 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition422 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := by
  have h831 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := inferInstance
  exact h831

private theorem condition423 : Nonempty TopologyByExample.RudinBernsteinSpace := by
  have h833 : Nonempty TopologyByExample.RudinBernsteinSpace := inferInstance
  exact h833

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(PreconnectedSpace (sp44)) :=
  have _h832 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  have _h834 : Nonempty TopologyByExample.RudinBernsteinSpace := condition423
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(TopologyByExample.PathPreconnectedSpace (sp44)) :=
  have _h837 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  have _h838 : Nonempty TopologyByExample.RudinBernsteinSpace := condition423
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(TopologyByExample.ArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact425 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : LocallyConnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
    TopologyByExample.KModifiedHewittBernsteinTPD.locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : LocallyConnectedSpace (sp44) :=
  propLogic138 _ _ _ fact427 Shared02.fact1086 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(LocallyPathConnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic7 _ _ _ fact396 fact408 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(LocallyPathConnectedSpace (sp44)) :=
  propLogic100 _ _ _ fact429 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic0 _ _ fact429 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic100 _ _ _ fact431 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic0 _ _ fact424 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic8 _ _ _ fact428 fact425 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  have _h857 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  have _h858 : Nonempty TopologyByExample.RudinBernsteinSpace := condition423
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : TopologyByExample.TotallyPathDisconnectedSpace (sp44) :=
  propLogic138 _ _ _ fact396 Shared02.fact1083 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : PreconnectedSpace TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
  propLogic3 _ _ fact405 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : ¬(TotallyDisconnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic9 _ _ _ fact437 fact408 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic100 _ _ _ fact438 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : ¬(TotallySeparatedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic1 _ _ fact438 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic100 _ _ _ fact440 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(ZeroDimensionalSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic1 _ _ fact413 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(ZeroDimensionalSpace (sp44)) :=
  propLogic100 _ _ _ fact442 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic8 _ _ _ fact397 fact438 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  propLogic100 _ _ _ fact444 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(DiscreteTopology (sp44)) :=
  propLogic100 _ _ _ fact408 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic100 _ _ _ fact407 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic0 _ _ fact407 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic100 _ _ _ fact448 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(TopologyByExample.CountablyMetacompactSpace (sp44)) :=
  propLogic97 _ _ _ Shared02.fact1060 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

private theorem fact451 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic27 _ _ _ fact402 fact406 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(CompactSpace TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic0 _ _ fact451 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(CompactSpace (sp44)) :=
  propLogic100 _ _ _ fact452 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(ParacompactSpace TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic39 _ _ _ fact402 fact416 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(ParacompactSpace (sp44)) :=
  propLogic100 _ _ _ fact454 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : T1Space TopologyByExample.IrregularLatticeBernsteinSpace :=
  propLogic3 _ _ fact456 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : T0Space TopologyByExample.IrregularLatticeBernsteinSpace :=
  propLogic3 _ _ fact457 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : T0Space (sp47) :=
  propLogic138 _ _ _ fact458 Shared02.fact1077 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : T1Space (sp47) :=
  propLogic138 _ _ _ fact457 Shared02.fact1069 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.IrregularLatticeBernsteinSpace := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : T25Space TopologyByExample.IrregularLatticeBernsteinSpace :=
  propLogic4 _ _ fact461 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : T2Space TopologyByExample.IrregularLatticeBernsteinSpace :=
  propLogic3 _ _ fact462 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : T2Space (sp47) :=
  propLogic138 _ _ _ fact463 Shared02.fact1059 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : T25Space (sp47) :=
  propLogic138 _ _ _ fact462 Shared02.fact1095 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : TopologyByExample.FunctionallyHausdorffSpace (sp47) :=
  propLogic138 _ _ _ fact461 Shared02.fact1078 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : ¬(RegularSpace TopologyByExample.IrregularLatticeBernsteinSpace) :=
    TopologyByExample.IrregularLatticeBernsteinSpace.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : ¬(RegularSpace (sp47)) :=
  propLogic100 _ _ _ fact467 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : ¬(CompletelyRegularSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic0 _ _ fact467 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : ¬(CompletelyRegularSpace (sp47)) :=
  propLogic100 _ _ _ fact469 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : R0Space TopologyByExample.IrregularLatticeBernsteinSpace :=
  propLogic3 _ _ fact457 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : ¬(NormalSpace TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic39 _ _ _ fact471 fact469 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : ¬(NormalSpace (sp47)) :=
  propLogic100 _ _ _ fact472 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : ¬(CompletelyNormalSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic0 _ _ fact472 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic100 _ _ _ fact474 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(PerfectlyNormalSpace TopologyByExample.IrregularLatticeBernsteinSpace)
    :=
  propLogic1 _ _ fact474 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic100 _ _ _ fact476 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition478 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := by
  have h939 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace :=
    TopologyByExample.IrregularLatticeBernsteinSpace.nonempty
  exact h939

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(PreconnectedSpace (sp47)) :=
  have _h940 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  have _h941 : Nonempty TopologyByExample.RudinBernsteinSpace := condition423
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(TopologyByExample.PathPreconnectedSpace (sp47)) :=
  have _h944 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  have _h945 : Nonempty TopologyByExample.RudinBernsteinSpace := condition423
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(TopologyByExample.ArcConnectedSpace (sp47)) :=
  propLogic0 _ _ fact480 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : LocallyConnectedSpace TopologyByExample.IrregularLatticeBernsteinSpace
    := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : LocallyConnectedSpace (sp47) :=
  propLogic138 _ _ _ fact482 Shared02.fact1086 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic0 _ _ fact467 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : ¬(DiscreteTopology TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic0 _ _ fact484 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(LocallyPathConnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic7 _ _ _ fact456 fact485 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic100 _ _ _ fact486 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic0 _ _ fact486 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic100 _ _ _ fact488 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  propLogic0 _ _ fact479 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic8 _ _ _ fact483 fact480 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  have _h968 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  have _h969 : Nonempty TopologyByExample.RudinBernsteinSpace := condition423
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : TopologyByExample.TotallyPathDisconnectedSpace (sp47) :=
  propLogic138 _ _ _ fact456 Shared02.fact1083 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : PreconnectedSpace TopologyByExample.IrregularLatticeBernsteinSpace :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : ¬(TotallyDisconnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic9 _ _ _ fact494 fact485 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic100 _ _ _ fact495 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(TotallySeparatedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic1 _ _ fact495 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic100 _ _ _ fact497 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(ZeroDimensionalSpace TopologyByExample.IrregularLatticeBernsteinSpace)
    :=
  propLogic1 _ _ fact469 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic100 _ _ _ fact499 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic8 _ _ _ fact457 fact495 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  propLogic100 _ _ _ fact501 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(DiscreteTopology (sp47)) :=
  propLogic100 _ _ _ fact485 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic100 _ _ _ fact484 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic0 _ _ fact484 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic100 _ _ _ fact505 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(TopologyByExample.CountablyMetacompactSpace (sp47)) :=
  propLogic97 _ _ _ Shared02.fact1060 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(TopologyByExample.RealcompactSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic1 _ _ fact469 (fun _ ↦ «conditional_rule.realcompact-implies-completely-regular» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(CompactSpace TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic38 _ _ _ fact463 fact508 (fun _ _ ↦
    «conditional_rule.compact-hausdorff-implies-realcompact» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(CompactSpace (sp47)) :=
  propLogic100 _ _ _ fact509 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(ParacompactSpace TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic39 _ _ _ fact463 fact472 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(ParacompactSpace (sp47)) :=
  propLogic100 _ _ _ fact511 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : TopologyByExample.HasClosedPoint
    TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
  have _h1011 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  propLogic3 _ _ fact397 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : T0Space (sp22) :=
  propLogic72 _ _ _ _ _ fact513 Shared02.fact1080 fact398 Shared02.fact1077
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : T1Space (sp22) :=
  propLogic72 _ _ _ _ _ fact513 Shared02.fact1080 fact397 Shared02.fact1069
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : T2Space (sp22) :=
  propLogic72 _ _ _ _ _ fact513 Shared02.fact1080 fact402 Shared02.fact1059
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : T25Space (sp22) :=
  propLogic72 _ _ _ _ _ fact513 Shared02.fact1080 fact401 Shared02.fact1095
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KModifiedHewittBernsteinTPD.Space))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic114 _ _ _ _ _ fact513 Shared02.fact1080 fact410
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : ¬(RegularSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact406 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic114 _ _ _ _ _ fact513 Shared02.fact1080 fact413
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : ¬(NormalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact416 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic114 _ _ _ _ _ fact513 Shared02.fact1080 fact418
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact420
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : PreconnectedSpace (sp22) :=
  propLogic70 _ _ _ _ _ fact513 Shared02.fact1080 fact437 Shared02.fact1072
    («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic2 _ _ _ fact396 fact409 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(TopologyByExample.PathPreconnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact525 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic0 _ _ fact525 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(TopologyByExample.ArcConnectedSpace (sp22)) :=
  propLogic114 _ _ _ _ _ fact513 Shared02.fact1080 fact527 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : LocallyConnectedSpace (sp22) :=
  propLogic72 _ _ _ _ _ fact513 Shared02.fact1080 fact427 Shared02.fact1086
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact429
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact431
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic8 _ _ _ fact427 fact429 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

private theorem condition533 : Nontrivial TopologyByExample.RudinBernsteinSpace := by
  have h1051 : Nontrivial TopologyByExample.RudinBernsteinSpace := inferInstance
  exact h1051

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  have _h1052 : Nontrivial TopologyByExample.RudinBernsteinSpace := condition533
  propLogic69 _ _ _ _ _ _ fact513 Shared02.fact1080 fact437 Shared02.fact1072 fact532
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact534 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic74 _ _ _ _ _ fact513 Shared02.fact1080 Shared02.fact1093
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : TopologyByExample.TotallyPathDisconnectedSpace (sp22) :=
  propLogic72 _ _ _ _ _ fact513 Shared02.fact1080 fact396 Shared02.fact1083
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact438
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact440
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact442
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact444 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(DiscreteTopology (sp22)) :=
  propLogic114 _ _ _ _ _ fact513 Shared02.fact1080 fact408 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact407 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic114 _ _ _ _ _ fact513 Shared02.fact1080 fact448
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(TopologyByExample.CountablyMetacompactSpace (sp22)) :=
  propLogic71 _ _ _ _ _ fact513 Shared02.fact1080 Shared02.fact1060
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : ¬(CompactSpace (sp22)) :=
  propLogic114 _ _ _ _ _ fact513 Shared02.fact1080 fact452 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : ¬(ParacompactSpace (sp22)) :=
  propLogic73 _ _ _ _ _ fact513 Shared02.fact1080 fact454 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : TopologyByExample.HasClosedPoint
    TopologyByExample.IrregularLatticeBernsteinSpace :=
  have _h1082 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  propLogic3 _ _ fact457 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : T0Space (sp26) :=
  propLogic72 _ _ _ _ _ fact548 Shared02.fact1080 fact458 Shared02.fact1077
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : T1Space (sp26) :=
  propLogic72 _ _ _ _ _ fact548 Shared02.fact1080 fact457 Shared02.fact1069
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : T2Space (sp26) :=
  propLogic72 _ _ _ _ _ fact548 Shared02.fact1080 fact463 Shared02.fact1059
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : T25Space (sp26) :=
  propLogic72 _ _ _ _ _ fact548 Shared02.fact1080 fact462 Shared02.fact1095
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : TopologyByExample.FunctionallyHausdorffSpace (sp26) :=
  propLogic70 _ _ _ _ _ fact548 Shared02.fact1080 fact461 Shared02.fact1078
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(RegularSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact467 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic114 _ _ _ _ _ fact548 Shared02.fact1080 fact469
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(NormalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact472 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic114 _ _ _ _ _ fact548 Shared02.fact1080 fact474
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact476
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : PreconnectedSpace (sp26) :=
  propLogic70 _ _ _ _ _ fact548 Shared02.fact1080 fact494 Shared02.fact1072
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IrregularLatticeBernsteinSpace))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(Subsingleton TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic1 _ _ fact485 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic2 _ _ _ fact456 fact560 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(TopologyByExample.PathPreconnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact561 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic0 _ _ fact561 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic114 _ _ _ _ _ fact548 Shared02.fact1080 fact563 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : LocallyConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ fact548 Shared02.fact1080 fact482 Shared02.fact1086
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : ¬(LocallyPathConnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact486
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact488
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic8 _ _ _ fact482 fact486 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  have _h1124 : Nontrivial TopologyByExample.RudinBernsteinSpace := condition533
  propLogic69 _ _ _ _ _ _ fact548 Shared02.fact1080 fact494 Shared02.fact1072 fact568
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact569 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic66 _ _ _ fact461 fact560 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact571
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : TopologyByExample.TotallyPathDisconnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ fact548 Shared02.fact1080 fact456 Shared02.fact1083
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact495
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact497
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact499
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact501 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(DiscreteTopology (sp26)) :=
  propLogic114 _ _ _ _ _ fact548 Shared02.fact1080 fact485 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact484 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic114 _ _ _ _ _ fact548 Shared02.fact1080 fact505
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(TopologyByExample.CountablyMetacompactSpace (sp26)) :=
  propLogic71 _ _ _ _ _ fact548 Shared02.fact1080 Shared02.fact1060
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(CompactSpace (sp26)) :=
  propLogic114 _ _ _ _ _ fact548 Shared02.fact1080 fact509 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(ParacompactSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact548 Shared02.fact1080 fact511 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.IrregularLatticeBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Balogh.Bouquet :=
  propLogic6 _ _ _ fact155 fact134 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : T25Space TopologyByExample.Balogh.Bouquet :=
  propLogic4 _ _ fact584 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : RegularSpace TopologyByExample.Balogh.Bouquet :=
  propLogic4 _ _ fact155 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.Balogh.Bouquet :=
  propLogic36 _ _ _ fact131 fact151 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.Balogh.Bouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : T0Space (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact314 fact398
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : T1Space (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact313 fact397
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : T2Space (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact329 fact402
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : T25Space (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact328 fact401
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact315
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : ¬(RegularSpace (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact319 fact513 fact406 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact316
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(NormalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact311 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(CompletelyNormalSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact312
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact322
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : PreconnectedSpace (sp11) :=
  propLogic70 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact307 fact437
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : ¬(TopologyByExample.PathPreconnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact299
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact300
    («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : LocallyConnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact305 fact427
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact308
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact321
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition604 : Nontrivial TopologyByExample.KModifiedHewittBernsteinTPD.Space := by
  have h1195 : Nontrivial TopologyByExample.KModifiedHewittBernsteinTPD.Space := inferInstance
  exact h1195

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  have _h1196 : Nontrivial TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition604
  propLogic69 _ _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact307 fact437 Shared03.fact320
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact605 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : TopologyByExample.StronglyConnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact306 fact405
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : TopologyByExample.TotallyPathDisconnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact297 fact396
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact326
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact330
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact331
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact327
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(DiscreteTopology (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact317
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact323
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact309
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(TopologyByExample.CountablyMetacompactSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact301
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(CompactSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact304
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : ¬(ParacompactSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact513 Shared03.fact324
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : T0Space (sp57) :=
  propLogic138 _ _ _ Shared03.fact512 Shared02.fact1115 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : T1Space (sp57) :=
  propLogic138 _ _ _ Shared03.fact513 Shared02.fact1105 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : T2Space (sp57) :=
  propLogic138 _ _ _ Shared03.fact490 Shared02.fact1097 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : T25Space (sp57) :=
  propLogic138 _ _ _ Shared03.fact514 Shared02.fact1131 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : TopologyByExample.FunctionallyHausdorffSpace (sp57) :=
  propLogic138 _ _ _ Shared03.fact506 Shared02.fact1116
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.IrregularLattice)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : ¬(RegularSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact486 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(CompletelyRegularSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact495 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(NormalSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact497 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(CompletelyNormalSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact498 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : ¬(PerfectlyNormalSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact511 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

private theorem condition629 : Nonempty TopologyByExample.RudinDowker.Space := by
  have h1246 : Nonempty TopologyByExample.RudinDowker.Space := inferInstance
  exact h1246

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(PreconnectedSpace (sp57)) :=
  have _h1245 : Nonempty TopologyByExample.IrregularLattice := condition356
  have _h1247 : Nonempty TopologyByExample.RudinDowker.Space := condition629
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.IrregularLattice))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(TopologyByExample.PathPreconnectedSpace (sp57)) :=
  have _h1250 : Nonempty TopologyByExample.IrregularLattice := condition356
  have _h1251 : Nonempty TopologyByExample.RudinDowker.Space := condition629
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(TopologyByExample.ArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact631 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(LocallyConnectedSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact508 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(LocallyPathConnectedSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact510 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact507 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic0 _ _ fact630 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact636 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : ¬(TopologyByExample.StronglyConnectedSpace (sp57)) :=
  have _h1266 : Nonempty TopologyByExample.IrregularLattice := condition356
  have _h1267 : Nonempty TopologyByExample.RudinDowker.Space := condition629
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : TopologyByExample.TotallyPathDisconnectedSpace (sp57) :=
  propLogic138 _ _ _ Shared03.fact509 Shared02.fact1121
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.IrregularLattice))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : TotallyDisconnectedSpace (sp57) :=
  propLogic138 _ _ _ Shared03.fact494 Shared02.fact1130
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.IrregularLattice)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : TotallySeparatedSpace (sp57) :=
  propLogic138 _ _ _ Shared03.fact489 Shared02.fact1129 («conditional_rule.sum-totally-separated»
    (X := (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(ZeroDimensionalSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact496 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  propLogic97 _ _ _ Shared02.fact1109 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(DiscreteTopology (sp57)) :=
  propLogic100 _ _ _ Shared03.fact505 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact487 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact488 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(TopologyByExample.CountablyMetacompactSpace (sp57)) :=
  propLogic97 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(CompactSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact484 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(ParacompactSpace (sp57)) :=
  propLogic100 _ _ _ Shared03.fact503 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : TopologyByExample.HasClosedPoint TopologyByExample.KhalimskyOmegaOne :=
    TopologyByExample.KhalimskyOmegaOne.hasClosedPoint

private theorem fact651 : TopologyByExample.HasClosedPoint (sp67) :=
  propLogic3 _ _ Shared03.fact539 (fun _ ↦ «conditional_rule.closed-extension-has-closed-point» (X
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : T0Space (sp67) :=
  propLogic26 _ _ Shared03.fact533 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : T0Space (sp6) :=
  propLogic184 _ _ _ _ _ fact650 fact651 Shared03.fact901 fact652 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition654 : Nonempty TopologyByExample.KhalimskyLine := by
  have h1299 : Nonempty TopologyByExample.KhalimskyLine := inferInstance
  exact h1299

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(T1Space (sp67)) :=
  have _h1300 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(T1Space (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact655 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(T2Space (sp67)) :=
  have _h1305 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : ¬(T2Space (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact657 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(T25Space (sp67)) :=
  propLogic1 _ _ fact657 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(T25Space (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact659 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  propLogic0 _ _ fact659 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic192 _ _ _ _ _ fact650 fact651 fact661 («conditional_rule.wedge-functionally-hausdorff»
    (X := (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : ¬(RegularSpace (sp67)) :=
  have _h1318 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : ¬(RegularSpace (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact663 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(CompletelyRegularSpace (sp67)) :=
  propLogic0 _ _ fact663 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic192 _ _ _ _ _ fact650 fact651 fact665 («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

private theorem fact667 : PreirreducibleSpace (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : TopologyByExample.StronglyConnectedSpace (sp67) :=
  propLogic4 _ _ fact667 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp67)))

private theorem fact669 : ¬(TopologyByExample.UltraconnectedSpace (sp67)) :=
  propLogic23 _ _ Shared03.fact527 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(NormalSpace (sp67)) :=
  propLogic8 _ _ _ fact668 fact669 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(NormalSpace (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact670 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.KhalimskyLine) :=
  propLogic0 _ _ Shared03.fact527 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-ultraconnected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp67)) :=
  propLogic23 _ _ fact672 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : ¬(CompletelyNormalSpace (sp67)) :=
  propLogic2 _ _ _ fact667 fact673 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic192 _ _ _ _ _ fact650 fact651 fact674 («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(PerfectlyNormalSpace (sp67)) :=
  have _h1345 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact676 («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : TopologyByExample.PathPreconnectedSpace (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : PreconnectedSpace (sp67) :=
  propLogic3 _ _ fact678 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : PreconnectedSpace (sp6) :=
  propLogic185 _ _ _ _ _ fact650 fact651 Shared03.fact886 fact679
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(TopologyByExample.PathPreconnectedSpace (sp6)) :=
  propLogic186 _ _ _ _ _ fact650 fact651 Shared03.fact887 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  have _h1358 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic192 _ _ _ _ _ fact650 fact651 fact682 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : LocallyPathConnectedSpace (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : LocallyConnectedSpace (sp67) :=
  propLogic3 _ _ fact684 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : LocallyConnectedSpace (sp6) :=
  propLogic184 _ _ _ _ _ fact650 fact651 Shared03.fact891 fact685
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic186 _ _ _ _ _ fact650 fact651 Shared03.fact888
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyOmegaOne))
    (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  have _h1371 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact688 («conditional_rule.wedge-locally-arc-connected» (X
    := (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic62 _ _ Shared03.fact549 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition691 : Nontrivial TopologyByExample.KhalimskyOmegaOne := by
  have h1377 : Nontrivial TopologyByExample.KhalimskyOmegaOne := inferInstance
  exact h1377

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  have _h1378 : Nontrivial TopologyByExample.KhalimskyOmegaOne := condition691
  propLogic110 _ _ _ _ _ _ fact650 fact651 Shared03.fact886 fact679 fact690
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y
    := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic1 _ _ fact692 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : TopologyByExample.StronglyConnectedSpace (sp6) :=
  propLogic184 _ _ _ _ _ fact650 fact651 Shared00.fact513 fact668
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  propLogic1 _ _ fact655 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact695
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(TotallyDisconnectedSpace (sp67)) :=
  have _h1390 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact697 («conditional_rule.wedge-totally-disconnected» (X
    := (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(TotallySeparatedSpace (sp67)) :=
  have _h1395 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact699 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(ZeroDimensionalSpace (sp67)) :=
  have _h1400 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact701 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : TopologyByExample.ScatteredSpace (sp67) :=
  propLogic26 _ _ Shared03.fact516 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : TopologyByExample.ScatteredSpace (sp6) :=
  propLogic184 _ _ _ _ _ fact650 fact651 Shared03.fact869 fact703
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(DiscreteTopology (sp67)) :=
  propLogic0 _ _ fact701 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(DiscreteTopology (sp6)) :=
  propLogic192 _ _ _ _ _ fact650 fact651 fact705 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  propLogic0 _ _ fact657 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact707 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  propLogic0 _ _ fact707 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic192 _ _ _ _ _ fact650 fact651 fact709 («conditional_rule.wedge-completely-metrizable» (X
    := (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

private theorem fact711 : TopologyByExample.HasIsolatedPoint (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-isolated-point» (X :=
    (TopologyByExample.KhalimskyLine)))

private theorem fact712 : ¬ IsMeagre (Set.univ : Set (sp67)) :=
  propLogic4 _ _ fact711 (fun _ ↦ «conditional_rule.isolated-point-implies-second-category» (X :=
    (sp67)))

private theorem fact713 : ¬(CountablyCompactSpace (sp67)) :=
  propLogic23 _ _ Shared03.fact521 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(TopologyByExample.CountablyMetacompactSpace (sp67)) :=
  propLogic75 _ _ _ _ fact712 fact667 fact713 (fun h1 _ _ ↦
    «conditional_rule.nonmeagre-hyperconnected-countably-metacompact-implies-countably-compact» (X
    := (sp67)) (h1 := h1))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(TopologyByExample.CountablyMetacompactSpace (sp6)) :=
  propLogic192 _ _ _ _ _ fact650 fact651 fact714 («conditional_rule.wedge-countably-metacompact» (X
    := (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : ¬(CompactSpace (sp67)) :=
  propLogic23 _ _ Shared03.fact522 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(CompactSpace (sp6)) :=
  propLogic192 _ _ _ _ _ fact650 fact651 fact716 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

private theorem fact718 : ¬(TopologyByExample.CountablyParacompactSpace (sp67)) :=
  propLogic39 _ _ _ fact667 fact713 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(ParacompactSpace (sp67)) :=
  propLogic1 _ _ fact718 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : ¬(ParacompactSpace (sp6)) :=
  propLogic191 _ _ _ _ _ fact650 fact651 fact719 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : T0Space (sp5) :=
  propLogic184 _ _ _ _ _ Shared03.fact885 fact651 Shared03.fact902 fact652
    («conditional_rule.wedge-t0» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(T1Space (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact655 («conditional_rule.wedge-t1» (X :=
    (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : ¬(T2Space (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact657 («conditional_rule.wedge-t2» (X :=
    (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : ¬(T25Space (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact659 («conditional_rule.wedge-urysohn» (X :=
    (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic192 _ _ _ _ _ Shared03.fact885 fact651 fact661
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : ¬(RegularSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact663 («conditional_rule.wedge-regular» (X :=
    (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic192 _ _ _ _ _ Shared03.fact885 fact651 fact665
    («conditional_rule.wedge-completely-regular» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(NormalSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact670 («conditional_rule.wedge-normal» (X :=
    (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic192 _ _ _ _ _ Shared03.fact885 fact651 fact674
    («conditional_rule.wedge-completely-normal» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact676
    («conditional_rule.wedge-perfectly-normal» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : PreconnectedSpace (sp5) :=
  propLogic185 _ _ _ _ _ Shared03.fact885 fact651 Shared03.fact881 fact679
    («conditional_rule.wedge-connected» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic184 _ _ _ _ _ Shared03.fact885 fact651 Shared03.fact897 fact678
    («conditional_rule.wedge-path-connected» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic192 _ _ _ _ _ Shared03.fact885 fact651 fact682 («conditional_rule.wedge-arc-connected»
    (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : LocallyConnectedSpace (sp5) :=
  propLogic184 _ _ _ _ _ Shared03.fact885 fact651 Shared03.fact892 fact685
    («conditional_rule.wedge-locally-connected» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared03.fact885 fact651 Shared03.fact893
    («conditional_rule.wedge-locally-path-connected» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact688
    («conditional_rule.wedge-locally-arc-connected» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic8 _ _ _ fact734 fact735 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  propLogic175 _ _ _ _ fact722 fact737 fact729 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp5)) (h1
    := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : TopologyByExample.StronglyConnectedSpace (sp5) :=
  propLogic184 _ _ _ _ _ Shared03.fact885 fact651 Shared03.fact900 fact668
    («conditional_rule.wedge-strongly-connected» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact695
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact697
    («conditional_rule.wedge-totally-disconnected» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact699
    («conditional_rule.wedge-totally-separated» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact701
    («conditional_rule.wedge-zero-dimensional» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : TopologyByExample.ScatteredSpace (sp5) :=
  propLogic184 _ _ _ _ _ Shared03.fact885 fact651 Shared03.fact870 fact703
    («conditional_rule.wedge-scattered» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : ¬(DiscreteTopology (sp5)) :=
  propLogic192 _ _ _ _ _ Shared03.fact885 fact651 fact705 («conditional_rule.wedge-discrete» (X :=
    (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact707 («conditional_rule.wedge-metrizable» (X
    := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic192 _ _ _ _ _ Shared03.fact885 fact651 fact709
    («conditional_rule.wedge-completely-metrizable» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : ¬(TopologyByExample.CountablyMetacompactSpace (sp5)) :=
  propLogic192 _ _ _ _ _ Shared03.fact885 fact651 fact714
    («conditional_rule.wedge-countably-metacompact» (X := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : ¬(CompactSpace (sp5)) :=
  propLogic192 _ _ _ _ _ Shared03.fact885 fact651 fact716 («conditional_rule.wedge-compact» (X :=
    (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(ParacompactSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared03.fact885 fact651 fact719 («conditional_rule.wedge-paracompact» (X
    := (sp66)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic223 _ _ _ Shared03.fact524 Shared03.fact517
    («conditional_rule.closed-extension-biconnected-reflection» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : TopologyByExample.HasClosedPoint TopologyByExample.IrregularLattice :=
  have _h1503 : Nonempty TopologyByExample.IrregularLattice := condition356
  propLogic3 _ _ Shared03.fact513 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point»
    (X := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(T0Space (sp60)) :=
  propLogic47 _ _ fact752 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(T1Space (sp60)) :=
  propLogic1 _ _ fact753 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(T2Space (sp60)) :=
  propLogic1 _ _ fact754 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(T25Space (sp60)) :=
  propLogic1 _ _ fact755 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  propLogic0 _ _ fact756 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : ¬(RegularSpace (sp60)) :=
  propLogic46 _ _ _ fact752 Shared03.fact486 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(CompletelyRegularSpace (sp60)) :=
  propLogic44 _ _ _ fact752 Shared03.fact495
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(NormalSpace (sp60)) :=
  propLogic46 _ _ _ fact752 Shared03.fact497 («conditional_rule.indiscrete-loop-blowup-normal» (X
    := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(CompletelyNormalSpace (sp60)) :=
  propLogic44 _ _ _ fact752 Shared03.fact498
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : ¬(PerfectlyNormalSpace (sp60)) :=
  propLogic46 _ _ _ fact752 Shared03.fact511
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.IrregularLattice) :=
  propLogic1 _ _ Shared03.fact482 (fun _ ↦
    «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(PreconnectedSpace TopologyByExample.IrregularLattice) :=
  propLogic8 _ _ _ Shared03.fact499 fact763 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(PreconnectedSpace (sp60)) :=
  propLogic44 _ _ _ fact752 fact764 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.IrregularLattice) :=
  propLogic8 _ _ _ Shared03.fact492 fact763 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  propLogic46 _ _ _ fact752 fact766 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.IrregularLattice) :=
  propLogic0 _ _ fact766 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic44 _ _ _ fact752 fact768 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(LocallyConnectedSpace (sp60)) :=
  propLogic46 _ _ _ fact752 Shared03.fact508
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(LocallyPathConnectedSpace (sp60)) :=
  propLogic46 _ _ _ fact752 Shared03.fact510
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic47 _ _ fact752 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic24 _ _ fact752 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic1 _ _ fact773 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  propLogic47 _ _ fact752 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  propLogic47 _ _ fact752 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : ¬(TotallyDisconnectedSpace (sp60)) :=
  propLogic0 _ _ fact776 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : ¬(TotallySeparatedSpace (sp60)) :=
  propLogic1 _ _ fact777 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(ZeroDimensionalSpace (sp60)) :=
  propLogic47 _ _ fact752 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  propLogic0 _ _ fact753 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp60)))

private theorem fact781 : ¬(WeaklyLocallyCompactSpace TopologyByExample.IrregularLattice) :=
  propLogic27 _ _ _ Shared03.fact490 Shared03.fact486 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact782 : ¬(WeaklyLocallyCompactSpace (sp60)) :=
  propLogic46 _ _ _ fact752 fact781
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : ¬(DiscreteTopology (sp60)) :=
  propLogic0 _ _ fact782 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  propLogic0 _ _ fact758 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  propLogic0 _ _ fact784 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic43 _ _ _ fact752 Shared03.fact501
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : ¬(CompactSpace (sp60)) :=
  propLogic44 _ _ _ fact752 Shared03.fact484 («conditional_rule.indiscrete-loop-blowup-compact» (X
    := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : ¬(ParacompactSpace (sp60)) :=
  propLogic46 _ _ _ fact752 Shared03.fact503 («conditional_rule.indiscrete-loop-blowup-paracompact»
    (X := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : T0Space (sp71) :=
  propLogic105 _ _ Shared03.fact512 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : T0Space (sp32) :=
  propLogic138 _ _ _ Shared03.fact512 fact789 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : T1Space (sp71) :=
  propLogic105 _ _ Shared03.fact513 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : T1Space (sp32) :=
  propLogic138 _ _ _ Shared03.fact513 fact791 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : T2Space (sp71) :=
  propLogic4 _ _ Shared03.fact490 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : T2Space (sp32) :=
  propLogic138 _ _ _ Shared03.fact490 fact793 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : T25Space (sp71) :=
  propLogic105 _ _ Shared03.fact514 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : T25Space (sp32) :=
  propLogic138 _ _ _ Shared03.fact514 fact795 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : TopologyByExample.FunctionallyHausdorffSpace (sp71) :=
  propLogic105 _ _ Shared03.fact506 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : TopologyByExample.FunctionallyHausdorffSpace (sp32) :=
  propLogic138 _ _ _ Shared03.fact506 fact797 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(RegularSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact486 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact495 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(NormalSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact497 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(CompletelyNormalSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact498 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact511 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

private theorem condition804 : Nonempty (sp71) := by
  have h1608 : Nonempty (sp71) := inferInstance
  exact h1608

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(PreconnectedSpace (sp32)) :=
  have _h1607 : Nonempty TopologyByExample.IrregularLattice := condition356
  have _h1609 : Nonempty (sp71) := condition804
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.IrregularLattice))
    (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  have _h1612 : Nonempty TopologyByExample.IrregularLattice := condition356
  have _h1613 : Nonempty (sp71) := condition804
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic0 _ _ fact806 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(LocallyConnectedSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact508 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact510 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact507 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  propLogic0 _ _ fact805 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : TopologyByExample.PathPreconnectedSpace (sp71) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  have _h1632 : Nonempty TopologyByExample.IrregularLattice := condition356
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact814 : ¬(Subsingleton (sp71)) :=
  propLogic1 _ _ fact813 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp71)) :=
  propLogic48 _ _ _ fact812 fact814 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic97 _ _ _ fact815 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic12 _ _ _ fact792 fact816 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  have _h1639 : Nonempty TopologyByExample.IrregularLattice := condition356
  have _h1640 : Nonempty (sp71) := condition804
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : PreconnectedSpace (sp71) :=
  propLogic3 _ _ fact812 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  propLogic32 _ _ Shared03.fact487 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : ¬(DiscreteTopology (sp71)) :=
  propLogic0 _ _ fact820 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : ¬(TotallyDisconnectedSpace (sp71)) :=
  propLogic9 _ _ _ fact819 fact821 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic97 _ _ _ fact822 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : ¬(TotallySeparatedSpace (sp71)) :=
  propLogic1 _ _ fact822 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic97 _ _ _ fact824 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact496 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  have _h1660 : Nonempty TopologyByExample.IrregularLattice := condition356
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic97 _ _ _ fact827 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(DiscreteTopology (sp32)) :=
  propLogic100 _ _ _ Shared03.fact505 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact487 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact488 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic105 _ _ Shared03.fact501 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic138 _ _ _ Shared03.fact501 fact832 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(CompactSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact484 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(ParacompactSpace (sp32)) :=
  propLogic100 _ _ _ Shared03.fact503 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(T0Space (sp31)) :=
  propLogic47 _ _ fact333 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(T1Space (sp31)) :=
  propLogic1 _ _ fact836 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : ¬(T2Space (sp31)) :=
  propLogic1 _ _ fact837 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(T25Space (sp31)) :=
  propLogic1 _ _ fact838 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic0 _ _ fact839 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : ¬(RegularSpace (sp31)) :=
  propLogic46 _ _ _ fact333 fact344 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(CompletelyRegularSpace (sp31)) :=
  propLogic44 _ _ _ fact333 fact346 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(NormalSpace (sp31)) :=
  propLogic46 _ _ _ fact333 fact348 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic44 _ _ _ fact333 fact350 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic46 _ _ _ fact333 fact352 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : PreconnectedSpace (sp31) :=
  propLogic43 _ _ _ fact333 fact375 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(TopologyByExample.PathPreconnectedSpace (sp31)) :=
  propLogic46 _ _ _ fact333 fact359 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic44 _ _ _ fact333 fact361 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(LocallyConnectedSpace (sp31)) :=
  propLogic46 _ _ _ fact333 fact363 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic46 _ _ _ fact333 fact365
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic47 _ _ fact333 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic24 _ _ fact333 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic1 _ _ fact852 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(TopologyByExample.StronglyConnectedSpace (sp31)) :=
  propLogic47 _ _ fact333 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic47 _ _ fact333 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic0 _ _ fact855 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic1 _ _ fact856 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic47 _ _ fact333 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic0 _ _ fact836 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(WeaklyLocallyCompactSpace (sp31)) :=
  propLogic46 _ _ _ fact333 fact376
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(DiscreteTopology (sp31)) :=
  propLogic0 _ _ fact860 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic0 _ _ fact841 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic0 _ _ fact862 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic18 _ _ Shared03.fact501 («conditional_rule.pathless-cone-countably-metacompact» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic43 _ _ _ fact333 fact864
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(CompactSpace (sp31)) :=
  propLogic44 _ _ _ fact333 fact392 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(ParacompactSpace (sp31)) :=
  propLogic46 _ _ _ fact333 fact394 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp68)))

private theorem fact868 : TopologyByExample.HasClosedPoint (sp54) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(T0Space (sp54)) :=
  propLogic47 _ _ Shared02.fact578 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(T0Space (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact869 («conditional_rule.wedge-t0» (X :=
    (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(T1Space (sp54)) :=
  propLogic1 _ _ fact869 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : ¬(T1Space (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact871 («conditional_rule.wedge-t1» (X :=
    (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(T2Space (sp54)) :=
  propLogic1 _ _ fact871 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(T2Space (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact873 («conditional_rule.wedge-t2» (X :=
    (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : ¬(T25Space (sp54)) :=
  propLogic1 _ _ fact873 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(T25Space (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact875 («conditional_rule.wedge-urysohn» (X :=
    (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic0 _ _ fact875 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact868 fact877
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(RegularSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact868 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 fact868 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : NormalSpace (sp54) :=
  propLogic45 _ _ _ Shared02.fact578 Shared02.fact567
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : NormalSpace (sp27) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact868 Shared01.fact1021 fact881
    («conditional_rule.wedge-normal» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : CompletelyNormalSpace (sp54) :=
  propLogic43 _ _ _ Shared02.fact578 Shared02.fact566
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : CompletelyNormalSpace (sp27) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact868 Shared01.fact1015 fact883
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact868 Shared01.fact1033
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : PreconnectedSpace (sp54) :=
  propLogic43 _ _ _ Shared02.fact578 Shared02.fact570
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : PreconnectedSpace (sp27) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact868 Shared01.fact1020 fact886
    («conditional_rule.wedge-connected» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : ¬(TopologyByExample.PathPreconnectedSpace (sp54)) :=
  propLogic46 _ _ _ Shared02.fact578 Shared02.fact586
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : ¬(TopologyByExample.PathPreconnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact888 («conditional_rule.wedge-path-connected»
    (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic44 _ _ _ Shared02.fact578 Shared02.fact562
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact868 fact890 («conditional_rule.wedge-arc-connected»
    (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : ¬(LocallyConnectedSpace (sp54)) :=
  propLogic46 _ _ _ Shared02.fact578 Shared02.fact583
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : ¬(LocallyConnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact892
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : ¬(LocallyPathConnectedSpace (sp54)) :=
  propLogic46 _ _ _ Shared02.fact578 Shared02.fact582
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact894
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic47 _ _ Shared02.fact578
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact896
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : ¬(LindelofSpace TopologyByExample.KnasterBingHBouquet) :=
  propLogic66 _ _ _ Shared02.fact571 Shared02.fact558 (fun _ _ ↦
    «conditional_rule.lindelof-countably-paracompact-implies-paracompact» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(SecondCountableTopology TopologyByExample.KnasterBingHBouquet) :=
  propLogic1 _ _ fact898 (fun _ ↦ «conditional_rule.second-countable-implies-lindelof» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(SecondCountableTopology (sp54)) :=
  propLogic46 _ _ _ Shared02.fact578 fact899
    («conditional_rule.indiscrete-loop-blowup-second-countable» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(SecondCountableTopology (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact900
    («conditional_rule.wedge-second-countable» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(Finite (sp27)) :=
  propLogic0 _ _ fact901 (fun _ ↦ «conditional_rule.finite-implies-second-countable» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  propLogic196 _ _ _ fact870 fact902 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X := (sp27)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : ¬(IndiscreteTopology (sp27)) :=
  propLogic0 _ _ fact885 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic196 _ _ _ fact870 fact904 (fun _ h2 ↦
    «conditional_rule.dispersion-point-not-t0-implies-indiscrete» (X := (sp27)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  propLogic47 _ _ Shared02.fact578
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact906
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic47 _ _ Shared02.fact578
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic0 _ _ fact908 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact910
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic1 _ _ fact910 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact912
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(ZeroDimensionalSpace (sp54)) :=
  propLogic47 _ _ Shared02.fact578 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact914
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  propLogic0 _ _ fact869 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact916 («conditional_rule.wedge-scattered» (X
    := (Prop)) (Y := (sp54)))

private theorem fact918 : ¬(WeaklyLocallyCompactSpace TopologyByExample.KnasterBingHBouquet) :=
  propLogic236 _ _ _ _ Shared02.fact573 Shared02.fact557 Shared02.fact561 (fun _ _ _ ↦
    «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

private theorem fact919 : ¬(WeaklyLocallyCompactSpace (sp54)) :=
  propLogic46 _ _ _ Shared02.fact578 fact918
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : ¬(DiscreteTopology (sp54)) :=
  propLogic0 _ _ fact919 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(DiscreteTopology (sp27)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact868 fact920 («conditional_rule.wedge-discrete» (X :=
    (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(ParacompactSpace (sp54)) :=
  propLogic46 _ _ _ Shared02.fact578 Shared02.fact558
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic0 _ _ fact922 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact923 («conditional_rule.wedge-metrizable» (X
    := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic0 _ _ fact923 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact868 fact925
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic43 _ _ _ Shared02.fact578 Shared02.fact572
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact868 Shared01.fact1025 fact927
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : ¬(CompactSpace (sp54)) :=
  propLogic44 _ _ _ Shared02.fact578 Shared02.fact563
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(CompactSpace (sp27)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact868 fact929 («conditional_rule.wedge-compact» (X :=
    (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : ¬(ParacompactSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact868 fact922 («conditional_rule.wedge-paracompact» (X
    := (Prop)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : T0Space (sp43) :=
  propLogic123 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1082 Shared02.fact575
    («conditional_rule.wedge-t0» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(T1Space (sp43)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1094
    («conditional_rule.wedge-t1» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(T2Space (sp43)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1095
    («conditional_rule.wedge-t2» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(T25Space (sp43)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1096
    («conditional_rule.wedge-urysohn» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  propLogic150 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1081
    («conditional_rule.wedge-functionally-hausdorff» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(RegularSpace (sp43)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1068
    («conditional_rule.wedge-regular» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : ¬(CompletelyRegularSpace (sp43)) :=
  propLogic150 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1069
    («conditional_rule.wedge-completely-regular» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : NormalSpace (sp43) :=
  propLogic123 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1084 Shared02.fact567
    («conditional_rule.wedge-normal» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : CompletelyNormalSpace (sp43) :=
  propLogic121 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1066 Shared02.fact566
    («conditional_rule.wedge-completely-normal» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : ¬(PerfectlyNormalSpace (sp43)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1092
    («conditional_rule.wedge-perfectly-normal» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : PreconnectedSpace (sp43) :=
  propLogic121 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1072 Shared02.fact570
    («conditional_rule.wedge-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : ¬(TopologyByExample.PathPreconnectedSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact586
    («conditional_rule.wedge-path-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic122 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact562
    («conditional_rule.wedge-arc-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : ¬(LocallyConnectedSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact583
    («conditional_rule.wedge-locally-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact582
    («conditional_rule.wedge-locally-path-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact580
    («conditional_rule.wedge-locally-arc-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

private theorem condition948 : Nontrivial TopologyByExample.KnasterBingHBouquet := by
  have h1902 : Nontrivial TopologyByExample.KnasterBingHBouquet := inferInstance
  exact h1902

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  have _h1903 : Nontrivial TopologyByExample.KnasterBingHBouquet := condition948
  propLogic69 _ _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1072 Shared02.fact570
    Shared03.fact1088 («conditional_rule.wedge-not-biconnected-left» (X := (Topology.WithUpper ℕ))
    (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic1 _ _ fact949 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact585
    («conditional_rule.wedge-strongly-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1093
    («conditional_rule.wedge-totally-path-disconnected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(TotallyDisconnectedSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact588
    («conditional_rule.wedge-totally-disconnected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact590
    («conditional_rule.wedge-totally-separated» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact592
    («conditional_rule.wedge-zero-dimensional» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact589
    («conditional_rule.wedge-scattered» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ¬(DiscreteTopology (sp43)) :=
  propLogic122 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact560
    («conditional_rule.wedge-discrete» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact559
    («conditional_rule.wedge-metrizable» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic122 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact564
    («conditional_rule.wedge-completely-metrizable» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic121 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared03.fact1076 Shared02.fact572
    («conditional_rule.wedge-countably-metacompact» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(CompactSpace (sp43)) :=
  propLogic122 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact563
    («conditional_rule.wedge-compact» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(ParacompactSpace (sp43)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 Shared02.fact578 Shared02.fact558
    («conditional_rule.wedge-paracompact» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : RegularSpace (sp54) :=
  propLogic45 _ _ _ Shared02.fact578 Shared02.fact587
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : CompletelyRegularSpace (sp54) :=
  propLogic43 _ _ _ Shared02.fact578 Shared02.fact569
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : PerfectlyNormalSpace (sp54) :=
  propLogic45 _ _ _ Shared02.fact578 Shared02.fact565
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic24 _ _ Shared02.fact578 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic1 _ _ fact966 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : TopologyByExample.HasClosedPoint (sp71) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : ¬(T0Space (sp35)) :=
  propLogic47 _ _ fact968 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(T1Space (sp35)) :=
  propLogic1 _ _ fact969 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : TopologyByExample.PathPreconnectedSpace (sp35) :=
  propLogic45 _ _ _ fact968 fact812 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic24 _ _ fact968 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(T2Space (sp35)) :=
  propLogic10 _ _ _ fact971 fact972 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : ¬(T25Space (sp35)) :=
  propLogic1 _ _ fact973 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic0 _ _ fact974 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : ¬(RegularSpace (sp71)) :=
  propLogic32 _ _ Shared03.fact486 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : ¬(RegularSpace (sp35)) :=
  propLogic46 _ _ _ fact968 fact976 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(CompletelyRegularSpace (sp71)) :=
  propLogic107 _ _ Shared03.fact495 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(CompletelyRegularSpace (sp35)) :=
  propLogic44 _ _ _ fact968 fact978 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : ¬(NormalSpace (sp71)) :=
  propLogic32 _ _ Shared03.fact497 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(NormalSpace (sp35)) :=
  propLogic46 _ _ _ fact968 fact980 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(CompletelyNormalSpace (sp71)) :=
  propLogic32 _ _ Shared03.fact498 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic44 _ _ _ fact968 fact982 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : ¬(PerfectlyNormalSpace (sp71)) :=
  propLogic13 _ _ Shared03.fact511 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic46 _ _ _ fact968 fact984 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : PreconnectedSpace (sp35) :=
  propLogic43 _ _ _ fact968 fact819 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : ¬(LocallyConnectedSpace (sp71)) :=
  propLogic32 _ _ Shared03.fact508 («conditional_rule.uniform-cone-locally-connected-reflection» (X
    := (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : ¬(LocallyConnectedSpace (sp35)) :=
  propLogic46 _ _ _ fact968 fact987 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(LocallyPathConnectedSpace (sp71)) :=
  propLogic32 _ _ Shared03.fact510
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic46 _ _ _ fact968 fact989
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic47 _ _ fact968 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic24 _ _ fact968 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact992 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  propLogic47 _ _ fact968 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic47 _ _ fact968 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic0 _ _ fact995 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic1 _ _ fact973 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic47 _ _ fact968 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic0 _ _ fact969 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp35)))

private theorem fact1000 : ¬(WeaklyLocallyCompactSpace (sp71)) :=
  propLogic107 _ _ Shared03.fact484 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact1001 : ¬(WeaklyLocallyCompactSpace (sp35)) :=
  propLogic46 _ _ _ fact968 fact1000
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : ¬(DiscreteTopology (sp35)) :=
  propLogic0 _ _ fact1001 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic0 _ _ fact977 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic0 _ _ fact1003 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic43 _ _ _ fact968 fact832
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(CompactSpace (sp71)) :=
  propLogic32 _ _ Shared03.fact484 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(CompactSpace (sp35)) :=
  propLogic44 _ _ _ fact968 fact1006 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(ParacompactSpace (sp71)) :=
  propLogic13 _ _ Shared03.fact503 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(ParacompactSpace (sp35)) :=
  propLogic46 _ _ _ fact968 fact1008 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(T0Space (sp34)) :=
  propLogic47 _ _ fact968 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(T1Space (sp34)) :=
  propLogic1 _ _ fact1010 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(T2Space (sp34)) :=
  propLogic1 _ _ fact1011 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(T25Space (sp34)) :=
  propLogic1 _ _ fact1012 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  propLogic0 _ _ fact1013 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(RegularSpace (sp34)) :=
  propLogic46 _ _ _ fact968 fact976 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic44 _ _ _ fact968 fact978 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(NormalSpace (sp34)) :=
  propLogic46 _ _ _ fact968 fact980 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : ¬(CompletelyNormalSpace (sp34)) :=
  propLogic44 _ _ _ fact968 fact982 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic46 _ _ _ fact968 fact984 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : PreconnectedSpace (sp34) :=
  propLogic43 _ _ _ fact968 fact819 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : TopologyByExample.PathPreconnectedSpace (sp34) :=
  propLogic45 _ _ _ fact968 fact812 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : TopologyByExample.ArcConnectedSpace (sp71) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : TopologyByExample.ArcConnectedSpace (sp34) :=
  propLogic43 _ _ _ fact968 fact1022 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(LocallyConnectedSpace (sp34)) :=
  propLogic46 _ _ _ fact968 fact987 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(LocallyPathConnectedSpace (sp34)) :=
  propLogic46 _ _ _ fact968 fact989
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic47 _ _ fact968 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic24 _ _ fact968 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic1 _ _ fact1027 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  propLogic47 _ _ fact968 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic47 _ _ fact968 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic0 _ _ fact1030 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic1 _ _ fact1031 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic47 _ _ fact968 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic0 _ _ fact1010 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp34)))

private theorem fact1035 : ¬(WeaklyLocallyCompactSpace (sp34)) :=
  propLogic46 _ _ _ fact968 fact1000
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(DiscreteTopology (sp34)) :=
  propLogic0 _ _ fact1035 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic0 _ _ fact1015 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic0 _ _ fact1037 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : TopologyByExample.CountablyMetacompactSpace (sp34) :=
  propLogic43 _ _ _ fact968 fact832
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(CompactSpace (sp34)) :=
  propLogic44 _ _ _ fact968 fact1006 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(ParacompactSpace (sp34)) :=
  propLogic46 _ _ _ fact968 fact1008 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact989 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic1 _ _ fact813 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h2094 : Nonempty TopologyByExample.IrregularLattice := condition356
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(ZeroDimensionalSpace (sp71)) :=
  have _h2097 : Nonempty TopologyByExample.IrregularLattice := condition356
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  propLogic32 _ _ Shared03.fact488
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(T0Space (sp65)) :=
  propLogic47 _ _ Shared01.fact485 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : ¬(T0Space (sp37)) :=
  propLogic93 _ _ _ fact1047 («conditional_rule.sum-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(T1Space (sp65)) :=
  propLogic1 _ _ fact1047 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(T1Space (sp37)) :=
  propLogic93 _ _ _ fact1049 («conditional_rule.sum-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(T2Space (sp65)) :=
  propLogic1 _ _ fact1049 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(T2Space (sp37)) :=
  propLogic93 _ _ _ fact1051 («conditional_rule.sum-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(T25Space (sp65)) :=
  propLogic1 _ _ fact1051 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(T25Space (sp37)) :=
  propLogic93 _ _ _ fact1053 («conditional_rule.sum-urysohn» (X := (TopologyByExample.KirchSpace))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  propLogic0 _ _ fact1053 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic93 _ _ _ fact1055 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(RegularSpace (sp65)) :=
  propLogic46 _ _ _ Shared01.fact485 Shared02.fact807
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : ¬(RegularSpace (sp37)) :=
  propLogic93 _ _ _ fact1057 («conditional_rule.sum-regular» (X := (TopologyByExample.KirchSpace))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(CompletelyRegularSpace (sp65)) :=
  propLogic44 _ _ _ Shared01.fact485 Shared02.fact808
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic93 _ _ _ fact1059 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(NormalSpace (sp65)) :=
  propLogic46 _ _ _ Shared01.fact485 Shared02.fact809
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(NormalSpace (sp37)) :=
  propLogic93 _ _ _ fact1061 («conditional_rule.sum-normal» (X := (TopologyByExample.KirchSpace))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : ¬(CompletelyNormalSpace (sp65)) :=
  propLogic44 _ _ _ Shared01.fact485 Shared02.fact810
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic93 _ _ _ fact1063 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic46 _ _ _ Shared01.fact485 Shared01.fact492
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic93 _ _ _ fact1065 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1067 : Nonempty TopologyByExample.KirchSpace := by
  have h2142 : Nonempty TopologyByExample.KirchSpace := inferInstance
  exact h2142

private theorem condition1068 : Nonempty (sp65) := by
  have h2144 : Nonempty (sp65) := inferInstance
  exact h2144

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(PreconnectedSpace (sp37)) :=
  have _h2143 : Nonempty TopologyByExample.KirchSpace := condition1067
  have _h2145 : Nonempty (sp65) := condition1068
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  have _h2148 : Nonempty TopologyByExample.KirchSpace := condition1067
  have _h2149 : Nonempty (sp65) := condition1068
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KirchSpace)) (Y
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic0 _ _ fact1070 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : LocallyConnectedSpace (sp65) :=
  propLogic45 _ _ _ Shared01.fact485 Shared02.fact826
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : LocallyConnectedSpace (sp37) :=
  propLogic137 _ _ _ Shared02.fact826 fact1072 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : ¬(LocallyPathConnectedSpace (sp65)) :=
  propLogic46 _ _ _ Shared01.fact485 Shared02.fact828
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic93 _ _ _ fact1074 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic47 _ _ Shared01.fact485
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic93 _ _ _ fact1076 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic0 _ _ fact1069 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic8 _ _ _ fact1073 fact1070 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  have _h2170 : Nonempty TopologyByExample.KirchSpace := condition1067
  have _h2171 : Nonempty (sp65) := condition1068
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  propLogic47 _ _ Shared01.fact485
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic93 _ _ _ fact1081 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard07
