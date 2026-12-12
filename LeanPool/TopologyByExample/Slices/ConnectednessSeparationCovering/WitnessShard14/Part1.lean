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
import LeanPool.TopologyByExample.Spaces.ArensPlane
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteChains
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KModifiedHewittCorkscrew
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.ScatteredDoubleSolomon
public import LeanPool.TopologyByExample.Spaces.ScatteredOmegaOneInterval
public import LeanPool.TopologyByExample.Spaces.ScatteredOmegaOneNatTail
public import LeanPool.TopologyByExample.Spaces.ScottArensBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.ScottArensSquare
public import LeanPool.TopologyByExample.Spaces.SierpinskiCircle
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SolomonCovering
public import LeanPool.TopologyByExample.Spaces.SolomonFamilies
public import LeanPool.TopologyByExample.Spaces.SolomonScattered
public import LeanPool.TopologyByExample.Spaces.SolomonVariant
public import LeanPool.TopologyByExample.Spaces.SolomonVariantDouble
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
public import LeanPool.TopologyByExample.Spaces.SplitOriginHewittCorkscrew
public import LeanPool.TopologyByExample.Spaces.StationaryGraphQuotients
public import LeanPool.TopologyByExample.Spaces.SwingleProfiles
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.TwoLimitSequence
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

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard14

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := (TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.SierpinskiCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := (TopologyByExample.Mysior) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := (TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := (Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := (TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := (Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := (TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := (TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := (TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := (OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := (TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := (TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := (TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := (WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := (WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := TopologyByExample.ClosedPointWedge (unitInterval) (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (unitInterval) ⊕ (TopologyByExample.RudinArcSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := TopologyByExample.ClosedPointWedge (ℝ) (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := TopologyByExample.IndiscreteLoopBlowUp (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp76 := (ℝ × WithTopology Bool ⊤) ⊕ (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp77 := (WithTopology Bool ⊤) ⊕ (Prop)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : ¬(T0Space (sp50)) :=
  propLogic47 _ _ Shared02.fact1118 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : ¬(T0Space (sp26)) :=
  propLogic93 _ _ _ fact0 («conditional_rule.sum-t0» (X := (TopologyByExample.Mysior)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : ¬(T1Space (sp50)) :=
  propLogic1 _ _ fact0 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : ¬(T1Space (sp26)) :=
  propLogic93 _ _ _ fact2 («conditional_rule.sum-t1» (X := (TopologyByExample.Mysior)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(T2Space (sp50)) :=
  propLogic1 _ _ fact2 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(T2Space (sp26)) :=
  propLogic93 _ _ _ fact4 («conditional_rule.sum-t2» (X := (TopologyByExample.Mysior)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(T25Space (sp50)) :=
  propLogic1 _ _ fact4 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(T25Space (sp26)) :=
  propLogic93 _ _ _ fact6 («conditional_rule.sum-urysohn» (X := (TopologyByExample.Mysior)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  propLogic0 _ _ fact6 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic93 _ _ _ fact8 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact10 : RegularSpace (sp50) :=
  propLogic45 _ _ _ Shared02.fact1118 Shared02.fact1124
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact11 : RegularSpace (sp26) :=
  propLogic137 _ _ _ Shared03.fact991 fact10 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic68 _ _ _ Shared03.fact973 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(NormalSpace (sp26)) :=
  propLogic68 _ _ _ Shared03.fact970 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(CompletelyNormalSpace (sp50)) :=
  propLogic44 _ _ _ Shared02.fact1118 Shared02.fact1100
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic93 _ _ _ fact14 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(PerfectlyNormalSpace (sp50)) :=
  propLogic46 _ _ _ Shared02.fact1118 Shared02.fact1101
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic93 _ _ _ fact16 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition18 : Nonempty TopologyByExample.Mysior := by
  have h38 : Nonempty TopologyByExample.Mysior := ⟨TopologyByExample.Mysior.infty⟩
  exact h38

private theorem condition19 : Nonempty (sp50) := by
  have h40 : Nonempty (sp50) := inferInstance
  exact h40

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(PreconnectedSpace (sp26)) :=
  have _h39 : Nonempty TopologyByExample.Mysior := condition18
  have _h41 : Nonempty (sp50) := condition19
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TopologyByExample.PathPreconnectedSpace (sp26)) :=
  have _h44 : Nonempty TopologyByExample.Mysior := condition18
  have _h45 : Nonempty (sp50) := condition19
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic0 _ _ fact21 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(LocallyConnectedSpace (sp50)) :=
  propLogic46 _ _ _ Shared02.fact1118 Shared02.fact1126
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(LocallyConnectedSpace (sp26)) :=
  propLogic93 _ _ _ fact23 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(LocallyPathConnectedSpace (sp50)) :=
  propLogic46 _ _ _ Shared02.fact1118 Shared02.fact1122
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(LocallyPathConnectedSpace (sp26)) :=
  propLogic93 _ _ _ fact25 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic47 _ _ Shared02.fact1118
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic93 _ _ _ fact27 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  propLogic0 _ _ fact20 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact29 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  have _h66 : Nonempty TopologyByExample.Mysior := condition18
  have _h67 : Nonempty (sp50) := condition19
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Mysior)) (Y
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic47 _ _ Shared02.fact1118
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic93 _ _ _ fact32 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic0 _ _ fact32 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic93 _ _ _ fact34 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic1 _ _ fact34 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic93 _ _ _ fact36 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(ZeroDimensionalSpace (sp50)) :=
  propLogic47 _ _ Shared02.fact1118 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic93 _ _ _ fact38 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic0 _ _ fact0 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic93 _ _ _ fact40 («conditional_rule.sum-scattered» (X := (TopologyByExample.Mysior)) (Y
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(WeaklyLocallyCompactSpace TopologyByExample.RudinDowker.Space) :=
  propLogic83 _ _ _ _ Shared02.fact1119 Shared02.fact1105 Shared02.fact1110 (fun _ _ _ ↦
    «conditional_rule.p-space-weakly-locally-compact-discrete» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(WeaklyLocallyCompactSpace (sp50)) :=
  propLogic46 _ _ _ Shared02.fact1118 fact42
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(DiscreteTopology (sp50)) :=
  propLogic0 _ _ fact43 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(DiscreteTopology (sp26)) :=
  propLogic93 _ _ _ fact44 («conditional_rule.sum-discrete» (X := (TopologyByExample.Mysior)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic0 _ _ fact16 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic93 _ _ _ fact46 («conditional_rule.sum-metrizable» (X := (TopologyByExample.Mysior)) (Y
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic0 _ _ fact46 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic93 _ _ _ fact48 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(TopologyByExample.CountablyMetacompactSpace (sp50)) :=
  propLogic44 _ _ _ Shared02.fact1118 Shared02.fact1114
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(TopologyByExample.CountablyMetacompactSpace (sp26)) :=
  propLogic93 _ _ _ fact50 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Mysior)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(CompactSpace (sp50)) :=
  propLogic44 _ _ _ Shared02.fact1118 Shared02.fact1099
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(CompactSpace (sp26)) :=
  propLogic93 _ _ _ fact52 («conditional_rule.sum-compact» (X := (TopologyByExample.Mysior)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(ParacompactSpace (sp50)) :=
  propLogic46 _ _ _ Shared02.fact1118 Shared02.fact1127
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(ParacompactSpace (sp26)) :=
  propLogic93 _ _ _ fact54 («conditional_rule.sum-paracompact» (X := (TopologyByExample.Mysior)) (Y
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : CompletelyRegularSpace (sp50) :=
  propLogic43 _ _ _ Shared02.fact1118 Shared02.fact1107
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : NormalSpace (sp50) :=
  propLogic45 _ _ _ Shared02.fact1118 Shared02.fact1104
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(PreconnectedSpace (sp50)) :=
  propLogic44 _ _ _ Shared02.fact1118 Shared02.fact1112
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RudinDowker.Space) :=
  propLogic1 _ _ Shared02.fact1112 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(TopologyByExample.PathPreconnectedSpace (sp50)) :=
  propLogic46 _ _ _ Shared02.fact1118 fact59
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.RudinDowker.Space) :=
  propLogic0 _ _ fact59 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  propLogic44 _ _ _ Shared02.fact1118 fact61
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic24 _ _ Shared02.fact1118 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic1 _ _ fact63 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  propLogic47 _ _ Shared02.fact1118
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : T0Space (sp70) :=
  propLogic137 _ _ _ Shared01.fact1119 Shared02.fact1115 («conditional_rule.sum-t0» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : T1Space (sp70) :=
  propLogic137 _ _ _ Shared01.fact1105 Shared02.fact1105 («conditional_rule.sum-t1» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : T2Space (sp70) :=
  propLogic137 _ _ _ Shared01.fact1104 Shared02.fact1097 («conditional_rule.sum-t2» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : T25Space (sp70) :=
  propLogic137 _ _ _ Shared01.fact1123 Shared02.fact1131 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : TopologyByExample.FunctionallyHausdorffSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact1103 Shared02.fact1116
    («conditional_rule.sum-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : RegularSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact1091 Shared02.fact1124 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : CompletelyRegularSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact1092 Shared02.fact1107 («conditional_rule.sum-completely-regular»
    (X := (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : NormalSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact1111 Shared02.fact1104 («conditional_rule.sum-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(CompletelyNormalSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1100 («conditional_rule.sum-completely-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(PerfectlyNormalSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1101 («conditional_rule.sum-perfectly-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition76 : Nonempty unitInterval := by
  have h158 : Nonempty unitInterval := inferInstance
  exact h158

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition77 : Nonempty TopologyByExample.RudinDowker.Space := by
  have h160 : Nonempty TopologyByExample.RudinDowker.Space := inferInstance
  exact h160

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(PreconnectedSpace (sp70)) :=
  have _h159 : Nonempty unitInterval := condition76
  have _h161 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(TopologyByExample.PathPreconnectedSpace (sp70)) :=
  have _h164 : Nonempty unitInterval := condition76
  have _h165 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact79 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(LocallyConnectedSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1126 («conditional_rule.sum-locally-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(LocallyPathConnectedSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1122 («conditional_rule.sum-locally-path-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1123 («conditional_rule.sum-locally-arc-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic0 _ _ fact78 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact1121 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic12 _ _ _ fact67 fact85 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(TopologyByExample.StronglyConnectedSpace (sp70)) :=
  have _h182 : Nonempty unitInterval := condition76
  have _h183 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(TotallyDisconnectedSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact1120 («conditional_rule.sum-totally-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(TotallySeparatedSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact1122 («conditional_rule.sum-totally-separated» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(ZeroDimensionalSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact1124 («conditional_rule.sum-zero-dimensional» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1109 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(DiscreteTopology (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1110 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1102 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1103 («conditional_rule.sum-completely-metrizable» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(TopologyByExample.CountablyMetacompactSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : ¬(CompactSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1099 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(ParacompactSpace (sp70)) :=
  propLogic93 _ _ _ Shared02.fact1127 («conditional_rule.sum-paracompact» (X := (unitInterval)) (Y
    := (TopologyByExample.RudinDowker.Space)))

private theorem fact98 : TopologyByExample.HasClosedPoint (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space)) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.RudinDowker.Space)))

private theorem fact99 : T0Space (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space)) :=
  propLogic105 _ _ Shared02.fact1115 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : T0Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact839 fact99
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : T1Space (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space)) :=
  propLogic105 _ _ Shared02.fact1105 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : T1Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact799 fact101
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : T2Space (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space)) :=
  propLogic4 _ _ Shared02.fact1097 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : T2Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact798 fact103
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(T25Space (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact483 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact484
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : ¬(RegularSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact807 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact808
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(NormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact809 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact810
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact492
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space)) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

private theorem fact113 : PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space)) :=
  propLogic3 _ _ fact112 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : PreconnectedSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact820 fact113
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TopologyByExample.PathPreconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))) :=
  propLogic32 _ _ Shared02.fact1126 («conditional_rule.uniform-cone-locally-connected-reflection»
    (X := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(LocallyConnectedSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 fact98 fact117 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))) :=
  have _h256 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(Subsingleton (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))) :=
  propLogic1 _ _ fact121 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))) :=
  propLogic48 _ _ _ fact112 fact122 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 fact98 fact123
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  propLogic12 _ _ _ fact102 fact124 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic12 _ _ _ fact102 fact124 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))) :=
  have _h266 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 fact98 fact127
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact496
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact497
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact498
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact836
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(DiscreteTopology (sp14)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact98 Shared02.fact823
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact472
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact473
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

private theorem fact136 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))) :=
  propLogic107 _ _ Shared02.fact1114 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : ¬(TopologyByExample.CountablyMetacompactSpace (sp14)) :=
  propLogic71 _ _ _ _ _ Shared01.fact485 fact98 fact136
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(CompactSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact471 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : ¬(ParacompactSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact98 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition140 : Nonempty (WithTopology Bool ⊤) := by
  have h293 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h293
  have h292 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h293
    exact (inferInstance))
  exact h292

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition141 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := by
  have h295 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := inferInstance
  exact h295

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : ¬(T0Space (sp61)) :=
  have _h294 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h296 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(T1Space (sp61)) :=
  have _h299 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h300 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(T2Space (sp61)) :=
  have _h303 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h304 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(T25Space (sp61)) :=
  have _h307 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h308 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  have _h311 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h312 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : TopologyByExample.ScatteredSpace
    TopologyByExample.ScatteredOmegaOneNatTail :=
    TopologyByExample.ScatteredOmegaOneNatTail.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : T0Space TopologyByExample.ScatteredOmegaOneNatTail :=
  propLogic4 _ _ fact147 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : PreconnectedSpace TopologyByExample.ScatteredOmegaOneNatTail :=
    TopologyByExample.ScatteredOmegaOneNatTail.preconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail) :=
    TopologyByExample.ScatteredOmegaOneNatTail.not_biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(Subsingleton TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic1 _ _ fact150 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(TotallyDisconnectedSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic9 _ _ _ fact149 fact151 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(T1Space TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic11 _ _ _ fact147 fact152 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

private theorem fact154 : ¬(R0Space TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic8 _ _ _ fact148 fact153 (fun _ _ ↦ «conditional_rule.r0-t0-implies-t1» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(RegularSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic1 _ _ fact154 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(RegularSpace (sp61)) :=
  have _h327 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h328 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic93 _ _ _ fact155 («conditional_rule.product-regular» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(CompletelyRegularSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic0 _ _ fact155 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(CompletelyRegularSpace (sp61)) :=
  have _h333 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h334 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic93 _ _ _ fact157 («conditional_rule.product-completely-regular» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : NormalSpace TopologyByExample.ScatteredOmegaOneNatTail :=
    TopologyByExample.ScatteredOmegaOneNatTail.normalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : NormalSpace (sp61) :=
  have _h337 : Nonempty (WithTopology Bool ⊤) := condition140
  propLogic45 _ _ _ Shared03.fact596 fact159 («conditional_rule.product-indiscrete-left-normal» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(CompletelyNormalSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
    TopologyByExample.ScatteredOmegaOneNatTail.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(CompletelyNormalSpace (sp61)) :=
  have _h340 : Nonempty (WithTopology Bool ⊤) := condition140
  propLogic28 _ _ fact161 («conditional_rule.product-completely-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(PerfectlyNormalSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic1 _ _ fact161 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(PerfectlyNormalSpace (sp61)) :=
  have _h345 : Nonempty (WithTopology Bool ⊤) := condition140
  propLogic28 _ _ fact163 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : PreconnectedSpace (sp61) :=
  propLogic49 _ _ _ Shared03.fact615 fact149 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail) :=
    TopologyByExample.ScatteredOmegaOneNatTail.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic8 _ _ _ fact147 fact166 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  have _h352 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h353 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic93 _ _ _ fact167 («conditional_rule.product-path-connected» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact168 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(LocallyConnectedSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic212 _ _ _ _ fact149 fact147 fact166 (fun _ _ _ ↦
    «conditional_rule.connected-locally-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : ¬(LocallyConnectedSpace (sp61)) :=
  have _h360 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h361 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic93 _ _ _ fact170 («conditional_rule.product-locally-connected» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : ¬(LocallyPathConnectedSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic1 _ _ fact170 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(LocallyPathConnectedSpace (sp61)) :=
  have _h366 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h367 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic93 _ _ _ fact172 («conditional_rule.product-locally-path-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact173 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic194 _ _ _ Shared03.fact597 fact151
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic1 _ _ fact175 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  have _h376 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h377 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic93 _ _ _ fact166 («conditional_rule.product-strongly-connected» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  have _h380 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h381 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(TotallyDisconnectedSpace (sp61)) :=
  have _h384 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h385 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(TotallySeparatedSpace (sp61)) :=
  have _h388 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h389 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(IndiscreteTopology TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic0 _ _ fact163 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(ZeroDimensionalSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic9 _ _ _ fact149 fact181 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(ZeroDimensionalSpace (sp61)) :=
  have _h396 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h397 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic93 _ _ _ fact182 («conditional_rule.product-zero-dimensional» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  have _h400 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h401 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(DiscreteTopology (sp61)) :=
  have _h404 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  have _h407 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h408 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  have _h411 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h412 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ScatteredOmegaOneNatTail) :=
    TopologyByExample.ScatteredOmegaOneNatTail.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(TopologyByExample.CountablyMetacompactSpace (sp61)) :=
  have _h415 : Nonempty (WithTopology Bool ⊤) := condition140
  propLogic28 _ _ fact188 («conditional_rule.product-countably-metacompact-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : ¬(CompactSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic238 _ _ _ _ fact149 fact147 fact166 (fun _ _ _ ↦
    «conditional_rule.compact-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(CompactSpace (sp61)) :=
  have _h420 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h421 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic93 _ _ _ fact190 («conditional_rule.product-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(ParacompactSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic256 _ _ _ _ _ fact159 fact149 fact147 fact166 (fun _ _ _ _ ↦
    «conditional_rule.normal-paracompact-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(ParacompactSpace (sp61)) :=
  have _h426 : Nonempty (WithTopology Bool ⊤) := condition140
  propLogic28 _ _ fact192 («conditional_rule.product-paracompact-second-factor» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic25 _ («conditional_rule.indiscrete-tail-blowup-has-closed-point» (X :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(T0Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact451 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(T1Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact454 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : ¬(T2Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact442 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : ¬(T25Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact443
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact444
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : RegularSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 fact194 Shared03.fact377 Shared01.fact450
    («conditional_rule.wedge-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : CompletelyRegularSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 fact194 Shared03.fact380 Shared01.fact436
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : NormalSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 fact194 Shared03.fact392 Shared01.fact448
    («conditional_rule.wedge-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(CompletelyNormalSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact435
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact432
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : PreconnectedSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 fact194 Shared03.fact383 Shared01.fact437
    («conditional_rule.wedge-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : TopologyByExample.PathPreconnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 fact194 Shared03.fact397 Shared01.fact441
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact429
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(LocallyConnectedSpace (sp11)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 fact194 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 fact194 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact446
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  propLogic196 _ _ _ fact195 fact203 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp11)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic1 _ _ Shared01.fact453 (fun _ ↦
    «conditional_rule.ultraconnected-implies-strongly-connected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

private theorem fact213 : ¬(TopologyByExample.UltraconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 fact212 («conditional_rule.wedge-ultraconnected»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic141 _ _ _ _ fact206 fact209 fact213 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp11)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact453
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact455
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact456
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact457
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact439
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact452
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(DiscreteTopology (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact440
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact433
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact434
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : ¬(TopologyByExample.CountablyMetacompactSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact438
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : ¬(CompactSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact431
    («conditional_rule.wedge-compact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : ¬(ParacompactSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact194 Shared01.fact449
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : ¬(T0Space (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact411
    («conditional_rule.wedge-t0» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : ¬(T1Space (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact414
    («conditional_rule.wedge-t1» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : ¬(T2Space (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact397
    («conditional_rule.wedge-t2» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : ¬(T25Space (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact398
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact399
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : RegularSpace (sp10) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared03.fact377 Shared01.fact410
    («conditional_rule.wedge-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : CompletelyRegularSpace (sp10) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared03.fact380 Shared01.fact390
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : NormalSpace (sp10) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared03.fact392 Shared01.fact404
    («conditional_rule.wedge-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact386
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact383
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : PreconnectedSpace (sp10) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared03.fact383 Shared01.fact391
    («conditional_rule.wedge-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : TopologyByExample.PathPreconnectedSpace (sp10) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared03.fact397 Shared01.fact408
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : TopologyByExample.ArcConnectedSpace (sp10) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared03.fact396 Shared01.fact374
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(LocallyConnectedSpace (sp10)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact396
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  propLogic196 _ _ _ fact227 fact235 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp10)) (h2 := h2))

private theorem fact244 : ¬(TopologyByExample.UltraconnectedSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact418
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic141 _ _ _ _ fact238 fact241 fact244 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp10)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact413
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact415
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact416
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact417
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact393
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact412
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : ¬(DiscreteTopology (sp10)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact394
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact384
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact385
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(TopologyByExample.CountablyMetacompactSpace (sp10)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact392
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(CompactSpace (sp10)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact380
    («conditional_rule.wedge-compact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(ParacompactSpace (sp10)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact400 Shared01.fact407
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : T0Space (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact727 Shared01.fact990
    («conditional_rule.wedge-t0» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : T1Space (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared03.fact371 Shared01.fact367
    («conditional_rule.wedge-t1» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : T2Space (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared03.fact370 Shared01.fact366
    («conditional_rule.wedge-t2» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : T25Space (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared00.fact1066 Shared01.fact1001
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : TopologyByExample.FunctionallyHausdorffSpace (sp31) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared00.fact1052 Shared01.fact991
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : RegularSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared03.fact377 Shared01.fact409
    («conditional_rule.wedge-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : CompletelyRegularSpace (sp31) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared03.fact380 Shared01.fact389
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : NormalSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared03.fact392 Shared01.fact387
    («conditional_rule.wedge-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact381
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact382
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : PreconnectedSpace (sp31) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared03.fact383 Shared01.fact370
    («conditional_rule.wedge-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : TopologyByExample.PathPreconnectedSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared03.fact397 Shared01.fact372
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : TopologyByExample.ArcConnectedSpace (sp31) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared03.fact396 Shared01.fact373
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(LocallyConnectedSpace (sp31)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared00.fact1056
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

private theorem condition274 : Nontrivial TopologyByExample.RudinArcSpace := by
  have h589 : Nontrivial TopologyByExample.RudinArcSpace := inferInstance
  exact h589

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  have _h590 : Nontrivial TopologyByExample.RudinArcSpace := condition274
  propLogic110 _ _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared03.fact383 Shared01.fact370
    Shared00.fact1053 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic1 _ _ fact275 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(TopologyByExample.StronglyConnectedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact997
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact999
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact998
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact1000
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact1002
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact995
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : ¬(DiscreteTopology (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact989
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact986
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact987
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(TopologyByExample.CountablyMetacompactSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : ¬(CompactSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(ParacompactSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact369 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(T0Space (sp67)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(T1Space (sp67)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(T2Space (sp67)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(T25Space (sp67)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : RegularSpace (sp67) :=
  propLogic137 _ _ _ Shared03.fact704 Shared02.fact1089 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : CompletelyRegularSpace (sp67) :=
  propLogic137 _ _ _ Shared03.fact681 Shared02.fact1071 («conditional_rule.sum-completely-regular»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : NormalSpace (sp67) :=
  propLogic137 _ _ _ Shared03.fact696 Shared02.fact1068 («conditional_rule.sum-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(CompletelyNormalSpace (sp67)) :=
  propLogic93 _ _ _ Shared02.fact1064 («conditional_rule.sum-completely-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(PerfectlyNormalSpace (sp67)) :=
  propLogic93 _ _ _ Shared02.fact1065 («conditional_rule.sum-perfectly-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

private theorem condition299 : Nonempty TopologyByExample.RudinBernsteinSpace := by
  have h640 : Nonempty TopologyByExample.RudinBernsteinSpace := inferInstance
  exact h640

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : ¬(PreconnectedSpace (sp67)) :=
  have _h639 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h641 : Nonempty TopologyByExample.RudinBernsteinSpace := condition299
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  have _h644 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h645 : Nonempty TopologyByExample.RudinBernsteinSpace := condition299
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact302 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact301 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : LocallyConnectedSpace (sp67) :=
  propLogic137 _ _ _ Shared03.fact631 Shared02.fact1086 («conditional_rule.sum-locally-connected»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : ¬(LocallyPathConnectedSpace (sp67)) :=
  propLogic93 _ _ _ Shared02.fact1084 («conditional_rule.sum-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic0 _ _ fact300 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic8 _ _ _ fact303 fact301 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(TopologyByExample.StronglyConnectedSpace (sp67)) :=
  have _h660 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h661 : Nonempty TopologyByExample.RudinBernsteinSpace := condition299
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(TotallyDisconnectedSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(TotallySeparatedSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(ZeroDimensionalSpace (sp67)) :=
  propLogic93 _ _ _ Shared02.fact1096 («conditional_rule.sum-zero-dimensional» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(DiscreteTopology (sp67)) :=
  propLogic68 _ _ _ Shared03.fact656 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : ¬(TopologyByExample.CountablyMetacompactSpace (sp67)) :=
  propLogic93 _ _ _ Shared02.fact1060 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : ¬(CompactSpace (sp67)) :=
  propLogic93 _ _ _ Shared02.fact1063 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(ParacompactSpace (sp67)) :=
  propLogic93 _ _ _ Shared02.fact1087 («conditional_rule.sum-paracompact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : T0Space (sp48) :=
  propLogic138 _ _ _ Shared03.fact941 Shared01.fact990 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : T1Space (sp48) :=
  propLogic138 _ _ _ Shared00.fact657 Shared01.fact367 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : T2Space (sp48) :=
  propLogic138 _ _ _ Shared01.fact890 Shared01.fact366 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : T25Space (sp48) :=
  propLogic138 _ _ _ Shared00.fact666 Shared01.fact1001 («conditional_rule.sum-urysohn» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : TopologyByExample.FunctionallyHausdorffSpace (sp48) :=
  propLogic138 _ _ _ Shared00.fact636 Shared01.fact991
    («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : RegularSpace (sp48) :=
  propLogic138 _ _ _ Shared02.fact506 Shared01.fact409 («conditional_rule.sum-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : CompletelyRegularSpace (sp48) :=
  propLogic138 _ _ _ Shared02.fact488 Shared01.fact389 («conditional_rule.sum-completely-regular»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : NormalSpace (sp48) :=
  propLogic138 _ _ _ Shared03.fact468 Shared01.fact387 («conditional_rule.sum-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic97 _ _ _ Shared01.fact381 («conditional_rule.sum-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition330 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h706 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h706

private theorem condition331 : Nonempty TopologyByExample.RudinArcSpace := by
  have h708 : Nonempty TopologyByExample.RudinArcSpace := inferInstance
  exact h708

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(PreconnectedSpace (sp48)) :=
  have _h707 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition330
  have _h709 : Nonempty TopologyByExample.RudinArcSpace := condition331
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(TopologyByExample.PathPreconnectedSpace (sp48)) :=
  have _h712 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition330
  have _h713 : Nonempty TopologyByExample.RudinArcSpace := condition331
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(TopologyByExample.ArcConnectedSpace (sp48)) :=
  propLogic0 _ _ fact333 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : LocallyConnectedSpace (sp48) :=
  propLogic138 _ _ _ Shared03.fact417 Shared01.fact402 («conditional_rule.sum-locally-connected» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(LocallyPathConnectedSpace (sp48)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic0 _ _ fact332 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic12 _ _ _ fact321 fact339 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  have _h730 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition330
  have _h731 : Nonempty TopologyByExample.RudinArcSpace := condition331
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(ZeroDimensionalSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(DiscreteTopology (sp48)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(TopologyByExample.CountablyMetacompactSpace (sp48)) :=
  propLogic97 _ _ _ Shared01.fact376 («conditional_rule.sum-countably-metacompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : ¬(CompactSpace (sp48)) :=
  propLogic97 _ _ _ Shared01.fact379 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : ¬(ParacompactSpace (sp48)) :=
  propLogic97 _ _ _ Shared01.fact406 («conditional_rule.sum-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(T0Space (sp22)) :=
  propLogic47 _ _ Shared01.fact795 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(T1Space (sp22)) :=
  propLogic1 _ _ fact352 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : ¬(T2Space (sp22)) :=
  propLogic1 _ _ fact353 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : ¬(T25Space (sp22)) :=
  propLogic1 _ _ fact354 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic0 _ _ fact355 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : RegularSpace (sp22) :=
  propLogic45 _ _ _ Shared01.fact795 Shared01.fact811
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : CompletelyRegularSpace (sp22) :=
  propLogic43 _ _ _ Shared01.fact795 Shared01.fact787
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(NormalSpace (sp22)) :=
  propLogic46 _ _ _ Shared01.fact795 Shared01.fact803
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic44 _ _ _ Shared01.fact795 Shared01.fact782
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic46 _ _ _ Shared01.fact795 Shared01.fact779
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : PreconnectedSpace (sp22) :=
  propLogic43 _ _ _ Shared01.fact795 Shared01.fact788
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  have _h779 : Nonempty TopologyByExample.RudinBernsteinSpace := condition299
  propLogic24 _ _ Shared02.fact1059 («conditional_rule.pathless-cone-not-biconnected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(Subsingleton (sp57)) :=
  propLogic1 _ _ fact363 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(TopologyByExample.PathPreconnectedSpace (sp57)) :=
  propLogic2 _ _ _ Shared01.fact797 fact364 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(TopologyByExample.PathPreconnectedSpace (sp22)) :=
  propLogic46 _ _ _ Shared01.fact795 fact365
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(TopologyByExample.ArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact365 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(TopologyByExample.ArcConnectedSpace (sp22)) :=
  propLogic44 _ _ _ Shared01.fact795 fact367
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : LocallyConnectedSpace (sp22) :=
  propLogic45 _ _ _ Shared01.fact795 Shared01.fact801
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic46 _ _ _ Shared01.fact795 Shared01.fact798
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic47 _ _ Shared01.fact795
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  propLogic24 _ _ Shared01.fact795 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact372 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic47 _ _ Shared01.fact795
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic47 _ _ Shared01.fact795
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic0 _ _ fact375 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic1 _ _ fact376 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic47 _ _ Shared01.fact795 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic0 _ _ fact352 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(WeaklyLocallyCompactSpace (sp22)) :=
  propLogic46 _ _ _ Shared01.fact795 Shared01.fact790
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(DiscreteTopology (sp22)) :=
  propLogic0 _ _ fact380 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic0 _ _ fact361 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic8 _ _ _ fact369 fact370 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(TopologyByExample.CountablyMetacompactSpace (sp22)) :=
  propLogic44 _ _ _ Shared01.fact795 Shared01.fact789
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(CompactSpace (sp22)) :=
  propLogic44 _ _ _ Shared01.fact795 Shared01.fact776
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(ParacompactSpace (sp22)) :=
  propLogic46 _ _ _ Shared01.fact795 Shared01.fact805
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : TopologyByExample.HasClosedPoint (sp47) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(T0Space (sp47)) :=
  propLogic47 _ _ Shared02.fact1080 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(T0Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact388 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(T1Space (sp47)) :=
  propLogic1 _ _ fact388 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(T1Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact390 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : ¬(T2Space (sp47)) :=
  propLogic1 _ _ fact390 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(T2Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact392 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : ¬(T25Space (sp47)) :=
  propLogic1 _ _ fact392 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : ¬(T25Space (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact394 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic0 _ _ fact394 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 fact387 fact396
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(RegularSpace (sp6)) :=
  propLogic149 _ _ _ _ _ Shared03.fact1031 fact387 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic111 _ _ _ _ _ Shared03.fact1031 fact387 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : NormalSpace (sp47) :=
  propLogic45 _ _ _ Shared02.fact1080 Shared02.fact1068
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : NormalSpace (sp6) :=
  propLogic113 _ _ _ _ _ Shared03.fact1031 fact387 Shared03.fact1037 fact400
    («conditional_rule.wedge-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic44 _ _ _ Shared02.fact1080 Shared02.fact1064
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 fact387 fact402
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic46 _ _ _ Shared02.fact1080 Shared02.fact1065
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact404
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : PreconnectedSpace (sp47) :=
  propLogic43 _ _ _ Shared02.fact1080 Shared02.fact1072
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : PreconnectedSpace (sp6) :=
  propLogic109 _ _ _ _ _ Shared03.fact1031 fact387 Shared03.fact1022 fact406
    («conditional_rule.wedge-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : ¬(Subsingleton TopologyByExample.RudinBernsteinSpace) :=
  propLogic1 _ _ Shared02.fact1076 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RudinBernsteinSpace) :=
  propLogic2 _ _ _ Shared02.fact1083 fact408 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(TopologyByExample.PathPreconnectedSpace (sp47)) :=
  propLogic46 _ _ _ Shared02.fact1080 fact409
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(TopologyByExample.PathPreconnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact410 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.RudinBernsteinSpace) :=
  propLogic0 _ _ fact409 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(TopologyByExample.ArcConnectedSpace (sp47)) :=
  propLogic44 _ _ _ Shared02.fact1080 fact412
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 fact387 fact413 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : LocallyConnectedSpace (sp47) :=
  propLogic45 _ _ _ Shared02.fact1080 Shared02.fact1086
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : LocallyConnectedSpace (sp6) :=
  propLogic113 _ _ _ _ _ Shared03.fact1031 fact387 Shared03.fact1035 fact415
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic46 _ _ _ Shared02.fact1080 Shared02.fact1084
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact417
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic47 _ _ Shared02.fact1080
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact419
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic196 _ _ _ fact389 fact403 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp6)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic8 _ _ _ fact416 fact411 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  propLogic47 _ _ Shared02.fact1080
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact423
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic47 _ _ Shared02.fact1080
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact425
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic0 _ _ fact425 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact427
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact427 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact429
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic47 _ _ Shared02.fact1080 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact431
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  propLogic0 _ _ fact388 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact433 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact431 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : ¬(DiscreteTopology (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 fact387 fact435 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic0 _ _ fact404 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact437 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic8 _ _ _ fact415 fact417 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 fact387 fact439
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : ¬(TopologyByExample.CountablyMetacompactSpace (sp47)) :=
  propLogic44 _ _ _ Shared02.fact1080 Shared02.fact1060
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(TopologyByExample.CountablyMetacompactSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 fact387 fact441
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(CompactSpace (sp47)) :=
  propLogic44 _ _ _ Shared02.fact1080 Shared02.fact1063
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(CompactSpace (sp6)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 fact387 fact443 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(ParacompactSpace (sp47)) :=
  propLogic46 _ _ _ Shared02.fact1080 Shared02.fact1087
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(ParacompactSpace (sp6)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 fact387 fact445 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.PosetTwoZeros)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : T0Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1029 Shared02.fact1077
    («conditional_rule.wedge-t0» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(T1Space (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1041
    («conditional_rule.wedge-t1» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(T2Space (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1042
    («conditional_rule.wedge-t2» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(T25Space (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1046
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(RegularSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : NormalSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1037 Shared02.fact1068
    («conditional_rule.wedge-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1012
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1013
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : PreconnectedSpace (sp25) :=
  propLogic70 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1022 Shared02.fact1072
    («conditional_rule.wedge-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 fact409
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1009
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : LocallyConnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1035 Shared02.fact1086
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared02.fact1084
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1034
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition463 : Nontrivial TopologyByExample.RudinBernsteinSpace := by
  have h977 : Nontrivial TopologyByExample.RudinBernsteinSpace := inferInstance
  exact h977

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  have _h978 : Nontrivial TopologyByExample.RudinBernsteinSpace := condition463
  propLogic69 _ _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1022 Shared02.fact1072
    Shared03.fact1032 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic1 _ _ fact464 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared02.fact1093
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1044
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1043
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1045
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1048
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared02.fact1091
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : ¬(DiscreteTopology (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1027
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1014
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared03.fact1015
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(TopologyByExample.CountablyMetacompactSpace (sp25)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared02.fact1060
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(CompactSpace (sp25)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared02.fact1063
    («conditional_rule.wedge-compact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : ¬(ParacompactSpace (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 Shared02.fact1080 Shared02.fact1087
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : RegularSpace (sp47) :=
  propLogic45 _ _ _ Shared02.fact1080 Shared02.fact1089
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : CompletelyRegularSpace (sp47) :=
  propLogic43 _ _ _ Shared02.fact1080 Shared02.fact1071
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  propLogic24 _ _ Shared02.fact1080 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact480 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : T0Space (sp40) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1119 Shared02.fact1077
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : T1Space (sp40) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1105 Shared02.fact1069
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : T2Space (sp40) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1104 Shared02.fact1059
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : T25Space (sp40) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1123 Shared02.fact1095
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : TopologyByExample.FunctionallyHausdorffSpace (sp40) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1103 Shared02.fact1078
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : RegularSpace (sp40) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1091 Shared02.fact1089
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : CompletelyRegularSpace (sp40) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1092 Shared02.fact1071
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : NormalSpace (sp40) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1111 Shared02.fact1068
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(CompletelyNormalSpace (sp40)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1064
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1065
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : PreconnectedSpace (sp40) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1094 Shared02.fact1072
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : ¬(TopologyByExample.PathPreconnectedSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 fact409
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 fact412
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : LocallyConnectedSpace (sp40) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1109 Shared02.fact1086
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1084
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1085
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  have _h1047 : Nontrivial TopologyByExample.RudinBernsteinSpace := condition463
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1094 Shared02.fact1072
    Shared01.fact1108 («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact498 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1093
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1090
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1094
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1096
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1091
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(DiscreteTopology (sp40)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1076
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1066
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1067
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(TopologyByExample.CountablyMetacompactSpace (sp40)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1060
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(CompactSpace (sp40)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1063
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(ParacompactSpace (sp40)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1080 Shared02.fact1087
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : TopologyByExample.HasClosedPoint (sp29) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(T0Space (sp8)) :=
  propLogic47 _ _ fact512 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : ¬(T1Space (sp8)) :=
  propLogic1 _ _ fact513 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : TopologyByExample.PathPreconnectedSpace (sp29) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : TopologyByExample.PathPreconnectedSpace (sp8) :=
  propLogic45 _ _ _ fact512 fact515 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic24 _ _ fact512 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : ¬(T2Space (sp8)) :=
  propLogic10 _ _ _ fact516 fact517 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : ¬(T25Space (sp8)) :=
  propLogic1 _ _ fact518 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  propLogic0 _ _ fact519 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : RegularSpace (sp29) :=
  propLogic4 _ _ Shared01.fact811 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : RegularSpace (sp8) :=
  propLogic45 _ _ _ fact512 fact521 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : CompletelyRegularSpace (sp29) :=
  propLogic105 _ _ Shared01.fact787 («conditional_rule.uniform-cone-completely-regular» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : CompletelyRegularSpace (sp8) :=
  propLogic43 _ _ _ fact512 fact523 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(NormalSpace (sp29)) :=
  propLogic32 _ _ Shared01.fact803 («conditional_rule.uniform-cone-normal-reflection» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(NormalSpace (sp8)) :=
  propLogic46 _ _ _ fact512 fact525 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic32 _ _ Shared01.fact782 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(CompletelyNormalSpace (sp8)) :=
  propLogic44 _ _ _ fact512 fact527 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic13 _ _ Shared01.fact779 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic46 _ _ _ fact512 fact529 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : PreconnectedSpace (sp29) :=
  propLogic3 _ _ fact515 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : PreconnectedSpace (sp8) :=
  propLogic43 _ _ _ fact512 fact531 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : LocallyConnectedSpace (sp29) :=
  propLogic4 _ _ Shared01.fact801 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : LocallyConnectedSpace (sp8) :=
  propLogic45 _ _ _ fact512 fact533 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(LocallyPathConnectedSpace (sp29)) :=
  propLogic32 _ _ Shared01.fact798
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic46 _ _ _ fact512 fact535
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic47 _ _ fact512 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  propLogic24 _ _ fact512 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact538 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  propLogic47 _ _ fact512 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic47 _ _ fact512 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic0 _ _ fact541 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic1 _ _ fact518 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic47 _ _ fact512 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic0 _ _ fact513 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp8)))

private theorem fact546 : ¬(WeaklyLocallyCompactSpace (sp29)) :=
  propLogic107 _ _ Shared01.fact776 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : ¬(WeaklyLocallyCompactSpace (sp8)) :=
  propLogic46 _ _ _ fact512 fact546
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(DiscreteTopology (sp8)) :=
  propLogic0 _ _ fact547 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic0 _ _ fact530 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic8 _ _ _ fact534 fact536 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(TopologyByExample.CountablyMetacompactSpace (sp29)) :=
  propLogic107 _ _ Shared01.fact789 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(TopologyByExample.CountablyMetacompactSpace (sp8)) :=
  propLogic44 _ _ _ fact512 fact551
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(CompactSpace (sp29)) :=
  propLogic32 _ _ Shared01.fact776 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(CompactSpace (sp8)) :=
  propLogic44 _ _ _ fact512 fact553 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : ¬(ParacompactSpace (sp29)) :=
  propLogic13 _ _ Shared01.fact805 («conditional_rule.uniform-cone-paracompact» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(ParacompactSpace (sp8)) :=
  propLogic46 _ _ _ fact512 fact555 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(T0Space (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact451 («conditional_rule.wedge-t0» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : ¬(T1Space (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact454 («conditional_rule.wedge-t1» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : ¬(T2Space (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact442 («conditional_rule.wedge-t2» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(T25Space (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact443
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact444
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : RegularSpace (sp5) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact194 Shared02.fact506 Shared01.fact450
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : CompletelyRegularSpace (sp5) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact194 Shared02.fact488 Shared01.fact436
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : NormalSpace (sp5) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact194 Shared03.fact468 Shared01.fact448
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact435
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact432
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : PreconnectedSpace (sp5) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact194 Shared03.fact437 Shared01.fact437
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact194 Shared03.fact455 Shared01.fact441
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact429
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : LocallyConnectedSpace (sp5) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact194 Shared03.fact417 Shared01.fact447
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact194 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact446
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

private theorem condition573 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := by
  have h1198 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h1198

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  have _h1199 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition573
  propLogic69 _ _ _ _ _ _ Shared03.fact408 fact194 Shared03.fact437 Shared01.fact437
    Shared01.fact445 («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic1 _ _ fact574 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact453
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact455
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact456
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact457
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact439
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact452
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(DiscreteTopology (sp5)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact440
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact433
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact434
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(TopologyByExample.CountablyMetacompactSpace (sp5)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact438
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(CompactSpace (sp5)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact431
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(ParacompactSpace (sp5)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact194 Shared01.fact449
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : ¬(T0Space (sp9)) :=
  propLogic107 _ _ fact352 («conditional_rule.uniform-cone-t0» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(T1Space (sp9)) :=
  propLogic107 _ _ fact353 («conditional_rule.uniform-cone-t1» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(T2Space (sp9)) :=
  propLogic32 _ _ fact354 («conditional_rule.uniform-cone-t2-reflection» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(T25Space (sp9)) :=
  propLogic107 _ _ fact355 («conditional_rule.uniform-cone-urysohn» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic107 _ _ fact356 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : RegularSpace (sp9) :=
  propLogic4 _ _ fact357 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : CompletelyRegularSpace (sp9) :=
  propLogic105 _ _ fact358 («conditional_rule.uniform-cone-completely-regular» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(NormalSpace (sp9)) :=
  propLogic32 _ _ fact359 («conditional_rule.uniform-cone-normal-reflection» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic32 _ _ fact360 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic13 _ _ fact361 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : TopologyByExample.PathPreconnectedSpace (sp9) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : PreconnectedSpace (sp9) :=
  propLogic3 _ _ fact598 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : TopologyByExample.ArcConnectedSpace (sp9) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : LocallyConnectedSpace (sp9) :=
  propLogic4 _ _ fact369 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic32 _ _ fact370 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic0 _ _ fact602 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp9)))

private theorem condition604 : Nonempty (sp22) := by
  have h1260 : Nonempty (sp22) := inferInstance
  exact h1260

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  have _h1261 : Nonempty (sp22) := condition604
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic1 _ _ fact605 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  have _h1266 : Nonempty (sp22) := condition604
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic1 _ _ fact589 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic1 _ _ fact589 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic1 _ _ fact590 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(ZeroDimensionalSpace (sp9)) :=
  have _h1275 : Nonempty (sp22) := condition604
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  have _h1278 : Nonempty (sp22) := condition604
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic32 _ _ fact382 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : ¬(DiscreteTopology (sp9)) :=
  propLogic0 _ _ fact613 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic32 _ _ fact383 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(TopologyByExample.CountablyMetacompactSpace (sp9)) :=
  propLogic107 _ _ fact384 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(CompactSpace (sp9)) :=
  propLogic32 _ _ fact385 («conditional_rule.uniform-cone-compact-reflection» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : ¬(ParacompactSpace (sp9)) :=
  propLogic13 _ _ fact386 («conditional_rule.uniform-cone-paracompact» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : T0Space (sp29) :=
  propLogic105 _ _ Shared01.fact814 («conditional_rule.uniform-cone-t0» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : T1Space (sp29) :=
  propLogic105 _ _ Shared01.fact815 («conditional_rule.uniform-cone-t1» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : T2Space (sp29) :=
  propLogic4 _ _ Shared01.fact816 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : T25Space (sp29) :=
  propLogic105 _ _ Shared01.fact820 («conditional_rule.uniform-cone-urysohn» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : TopologyByExample.FunctionallyHausdorffSpace (sp29) :=
  propLogic105 _ _ Shared01.fact794 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : TopologyByExample.ArcConnectedSpace (sp29) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic0 _ _ fact535 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp29)))

private theorem fact626 : ¬(∀ S : Set (Set (sp57)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) :=
  have _h1310 : Nonempty TopologyByExample.RudinBernsteinSpace := condition299
  propLogic22 _ («conditional_rule.pathless-cone-not-countable-chain-condition» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

private theorem fact627 : ¬(∀ S : Set (Set (sp29)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) :=
  propLogic13 _ _ fact626 («conditional_rule.uniform-cone-countable-chain-condition» (X := (sp57)))

private theorem fact628 : ¬(PreirreducibleSpace (sp29)) :=
  propLogic1 _ _ fact627 (fun _ ↦
    «conditional_rule.hyperconnected-implies-countable-chain-condition» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic53 _ _ _ _ fact620 fact533 fact628 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic8 _ _ _ fact533 fact535 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(IndiscreteTopology (sp29)) :=
  propLogic0 _ _ fact529 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  propLogic48 _ _ _ fact523 fact631 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic32 _ _ Shared01.fact780 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(DiscreteTopology (sp29)) :=
  propLogic0 _ _ fact633 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp29)))

private theorem fact635 : ¬(Subsingleton (sp29)) :=
  propLogic1 _ _ fact634 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic48 _ _ _ fact515 fact635 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic9 _ _ _ fact531 fact634 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic1 _ _ fact637 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic9 _ _ _ fact533 fact529 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic8 _ _ _ fact620 fact637 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic32 _ _ Shared01.fact781
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(T0Space (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact411
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(T1Space (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact414
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(T2Space (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact397
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(T25Space (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact398
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact399
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : RegularSpace (sp4) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared02.fact506 Shared01.fact410
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : CompletelyRegularSpace (sp4) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared02.fact488 Shared01.fact390
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : NormalSpace (sp4) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared03.fact468 Shared01.fact404
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(CompletelyNormalSpace (sp4)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact386
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact383
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : PreconnectedSpace (sp4) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared03.fact437 Shared01.fact391
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared03.fact455 Shared01.fact408
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : TopologyByExample.ArcConnectedSpace (sp4) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared03.fact454 Shared01.fact374
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : LocallyConnectedSpace (sp4) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared03.fact417 Shared01.fact403
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact396
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  have _h1372 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition573
  propLogic69 _ _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared03.fact437 Shared01.fact391
    Shared01.fact401 («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact658 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact413
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact415
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact416
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact417
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact393
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact412
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(DiscreteTopology (sp4)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact394
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact384
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact385
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(TopologyByExample.CountablyMetacompactSpace (sp4)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact392
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(CompactSpace (sp4)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact380
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(ParacompactSpace (sp4)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact400 Shared01.fact407
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : T0Space (sp23) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact941 Shared01.fact990
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : T1Space (sp23) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact657 Shared01.fact367
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : T2Space (sp23) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared01.fact890 Shared01.fact366
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : T25Space (sp23) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact666 Shared01.fact1001
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : TopologyByExample.FunctionallyHausdorffSpace (sp23) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact636 Shared01.fact991
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : RegularSpace (sp23) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared02.fact506 Shared01.fact409
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : CompletelyRegularSpace (sp23) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared02.fact488 Shared01.fact389
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : NormalSpace (sp23) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact468 Shared01.fact387
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared01.fact381
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact464
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : PreconnectedSpace (sp23) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact437 Shared01.fact370
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : TopologyByExample.PathPreconnectedSpace (sp23) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact455 Shared01.fact372
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : TopologyByExample.ArcConnectedSpace (sp23) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact454 Shared01.fact373
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : LocallyConnectedSpace (sp23) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact417 Shared01.fact402
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  have _h1433 : Nontrivial TopologyByExample.RudinArcSpace := condition274
  propLogic69 _ _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact437 Shared01.fact370
    Shared00.fact640 («conditional_rule.wedge-not-biconnected-left» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic1 _ _ fact688 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact660
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact665
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact669
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(DiscreteTopology (sp23)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact632
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared00.fact617
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(TopologyByExample.CountablyMetacompactSpace (sp23)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(CompactSpace (sp23)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(ParacompactSpace (sp23)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact369 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(T0Space (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact411
    («conditional_rule.wedge-t0» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(T1Space (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact414
    («conditional_rule.wedge-t1» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(T2Space (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact397
    («conditional_rule.wedge-t2» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(T25Space (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact398
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact399
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(RegularSpace (sp7)) :=
  propLogic149 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : NormalSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared03.fact1037 Shared01.fact404
    («conditional_rule.wedge-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(CompletelyNormalSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact386
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact383
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : PreconnectedSpace (sp7) :=
  propLogic109 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared03.fact1022 Shared01.fact391
    («conditional_rule.wedge-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : TopologyByExample.PathPreconnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared03.fact1040 Shared01.fact408
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic111 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared03.fact1009
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : LocallyConnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared03.fact1035 Shared01.fact403
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : LocallyPathConnectedSpace (sp7) :=
  propLogic113 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared03.fact1036 Shared01.fact395
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact396
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  propLogic196 _ _ _ fact702 fact710 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp7)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact413
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic8 _ _ _ fact715 fact719 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact415
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact416
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact417
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact393
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact412
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : ¬(DiscreteTopology (sp7)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact394
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact384
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact385
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(TopologyByExample.CountablyMetacompactSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact392
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(CompactSpace (sp7)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact380
    («conditional_rule.wedge-compact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : ¬(ParacompactSpace (sp7)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1031 Shared01.fact400 Shared01.fact407
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : T0Space (sp28) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1029 Shared01.fact990
    («conditional_rule.wedge-t0» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : ¬(T1Space (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1041
    («conditional_rule.wedge-t1» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(T2Space (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1042
    («conditional_rule.wedge-t2» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(T25Space (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1046
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(RegularSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : NormalSpace (sp28) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1037 Shared01.fact387
    («conditional_rule.wedge-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1012
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1013
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : PreconnectedSpace (sp28) :=
  propLogic70 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1022 Shared01.fact370
    («conditional_rule.wedge-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1040 Shared01.fact372
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1009
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : LocallyConnectedSpace (sp28) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1035 Shared01.fact402
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : LocallyPathConnectedSpace (sp28) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1036 Shared01.fact371
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1034
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  have _h1554 : Nontrivial TopologyByExample.RudinArcSpace := condition274
  propLogic69 _ _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1022 Shared01.fact370
    Shared03.fact1032 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic1 _ _ fact748 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared01.fact997
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1044
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1043
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1045
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1048
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared01.fact995
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(DiscreteTopology (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1027
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1014
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared03.fact1015
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(TopologyByExample.CountablyMetacompactSpace (sp28)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(CompactSpace (sp28)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(ParacompactSpace (sp28)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 Shared01.fact369 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : T0Space (sp33) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact1109 Shared03.fact565
    («conditional_rule.wedge-t0» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(T1Space (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact560
    («conditional_rule.wedge-t1» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(T2Space (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact561
    («conditional_rule.wedge-t2» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(T25Space (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact572
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact573
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(RegularSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : CompletelyNormalSpace TopologyByExample.SierpinskiCircle :=
    TopologyByExample.SierpinskiCircle.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : NormalSpace TopologyByExample.SierpinskiCircle :=
  propLogic4 _ _ fact769 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : NormalSpace (sp33) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 fact770 Shared03.fact578
    («conditional_rule.wedge-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : CompletelyNormalSpace (sp33) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 fact769 Shared03.fact564
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : PreconnectedSpace (sp33) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact1100 Shared03.fact570
    («conditional_rule.wedge-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : TopologyByExample.PathPreconnectedSpace (sp33) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact1099 Shared03.fact569
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : TopologyByExample.ArcConnectedSpace (sp33) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact1097 Shared03.fact555
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : LocallyConnectedSpace (sp33) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact1107 Shared03.fact577
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : LocallyPathConnectedSpace (sp33) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact1106 Shared03.fact576
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic149 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact1105
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SierpinskiCircle) :=
    TopologyByExample.SierpinskiCircle.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SierpinskiCircle) :=
  propLogic8 _ _ _ Shared03.fact1107 fact780 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SierpinskiCircle)))

private theorem condition782 : Nontrivial TopologyByExample.MixedRay := by
  have h1619 : Nontrivial TopologyByExample.MixedRay := inferInstance
  exact h1619

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  have _h1620 : Nontrivial TopologyByExample.MixedRay := condition782
  propLogic110 _ _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact1100 Shared03.fact570
    fact781 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic1 _ _ fact783 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact583
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact585
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.SierpinskiCircle))
    (Y := (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact584
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact586
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact587
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact581
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : ¬(DiscreteTopology (sp33)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact571
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact562
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact563
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(TopologyByExample.CountablyMetacompactSpace (sp33)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : ¬(CompactSpace (sp33)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(ParacompactSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact574 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.MixedRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : T2Space TopologyByExample.SplitOriginHewittCorkscrew.Space :=
    TopologyByExample.SplitOriginHewittCorkscrew.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : T1Space TopologyByExample.SplitOriginHewittCorkscrew.Space :=
  propLogic3 _ _ fact797 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : T0Space TopologyByExample.SplitOriginHewittCorkscrew.Space :=
  propLogic3 _ _ fact798 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : T0Space (sp41) :=
  propLogic138 _ _ _ Shared01.fact931 fact799 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : T1Space (sp41) :=
  propLogic138 _ _ _ Shared01.fact920 fact798 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : T2Space (sp41) :=
  propLogic138 _ _ _ Shared01.fact919 fact797 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(T25Space TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
    TopologyByExample.SplitOriginHewittCorkscrew.not_urysohnSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(T25Space (sp41)) :=
  propLogic97 _ _ _ fact803 («conditional_rule.sum-urysohn» (X := (TopologyByExample.RadialPlane))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic0 _ _ fact803 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic97 _ _ _ fact805 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(RegularSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact905 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(CompletelyRegularSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact911 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(NormalSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact909 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact910 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact928 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

private theorem condition812 : Nonempty TopologyByExample.RadialPlane := by
  have h1675 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h1675

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition813 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := by
  have h1677 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := inferInstance
  exact h1677

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : ¬(PreconnectedSpace (sp41)) :=
  have _h1676 : Nonempty TopologyByExample.RadialPlane := condition812
  have _h1678 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  have _h1681 : Nonempty TopologyByExample.RadialPlane := condition812
  have _h1682 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.RadialPlane))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic0 _ _ fact815 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : LocallyPathConnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space :=
    TopologyByExample.SplitOriginHewittCorkscrew.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : LocallyConnectedSpace TopologyByExample.SplitOriginHewittCorkscrew.Space
    :=
  propLogic3 _ _ fact817 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : LocallyConnectedSpace (sp41) :=
  propLogic138 _ _ _ Shared01.fact926 fact818 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : LocallyPathConnectedSpace (sp41) :=
  propLogic138 _ _ _ Shared01.fact925 fact817 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space :=
  propLogic49 _ _ _ fact797 fact817 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : TopologyByExample.LocallyArcConnectedSpace (sp41) :=
  propLogic138 _ _ _ Shared01.fact924 fact821 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic0 _ _ fact814 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact933 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic12 _ _ _ fact801 fact824 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  have _h1703 : Nonempty TopologyByExample.RadialPlane := condition812
  have _h1704 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact932 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact934 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact935 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact929 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(DiscreteTopology (sp41)) :=
  propLogic100 _ _ _ Shared01.fact915 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact906 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact907 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(TopologyByExample.CountablyMetacompactSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(CompactSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact903 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(ParacompactSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact927 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : T0Space (sp72) :=
  propLogic137 _ _ _ Shared01.fact1119 Shared01.fact990 («conditional_rule.sum-t0» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : T1Space (sp72) :=
  propLogic137 _ _ _ Shared01.fact1105 Shared01.fact367 («conditional_rule.sum-t1» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : T2Space (sp72) :=
  propLogic137 _ _ _ Shared01.fact1104 Shared01.fact366 («conditional_rule.sum-t2» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : T25Space (sp72) :=
  propLogic137 _ _ _ Shared01.fact1123 Shared01.fact1001 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : TopologyByExample.FunctionallyHausdorffSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact1103 Shared01.fact991
    («conditional_rule.sum-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : RegularSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact1091 Shared01.fact409 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : CompletelyRegularSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact1092 Shared01.fact389 («conditional_rule.sum-completely-regular»
    (X := (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : NormalSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact1111 Shared01.fact387 («conditional_rule.sum-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : ¬(CompletelyNormalSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact381 («conditional_rule.sum-completely-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : ¬(PerfectlyNormalSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact382 («conditional_rule.sum-perfectly-normal» (X := (unitInterval))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(PreconnectedSpace (sp72)) :=
  have _h1747 : Nonempty unitInterval := condition76
  have _h1748 : Nonempty TopologyByExample.RudinArcSpace := condition331
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(TopologyByExample.PathPreconnectedSpace (sp72)) :=
  have _h1751 : Nonempty unitInterval := condition76
  have _h1752 : Nonempty TopologyByExample.RudinArcSpace := condition331
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact848 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : LocallyConnectedSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact1109 Shared01.fact402 («conditional_rule.sum-locally-connected»
    (X := (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : LocallyPathConnectedSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact1110 Shared01.fact371
    («conditional_rule.sum-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : TopologyByExample.LocallyArcConnectedSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact1081 Shared01.fact994
    («conditional_rule.sum-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic0 _ _ fact847 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact999 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic12 _ _ _ fact838 fact854 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  have _h1769 : Nonempty unitInterval := condition76
  have _h1770 : Nonempty TopologyByExample.RudinArcSpace := condition331
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : ¬(TotallyDisconnectedSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact998 («conditional_rule.sum-totally-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(TotallySeparatedSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact1000 («conditional_rule.sum-totally-separated» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(ZeroDimensionalSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact1002 («conditional_rule.sum-zero-dimensional» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact995 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(DiscreteTopology (sp72)) :=
  propLogic93 _ _ _ Shared01.fact989 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact986 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact987 («conditional_rule.sum-completely-metrizable» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(TopologyByExample.CountablyMetacompactSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact376 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : ¬(CompactSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact379 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(ParacompactSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact406 («conditional_rule.sum-paracompact» (X := (unitInterval)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : TopologyByExample.HasClosedPoint
    TopologyByExample.SplitOriginHewittCorkscrew.Space :=
  have _h1794 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic3 _ _ fact798 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : T0Space (sp20) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact931 fact799
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : T1Space (sp20) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact920 fact798
    («conditional_rule.wedge-t1» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : T2Space (sp20) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact919 fact797
    («conditional_rule.wedge-t2» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(T25Space (sp20)) :=
  propLogic74 _ _ _ _ _ Shared01.fact922 fact867 fact803 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic71 _ _ _ _ _ Shared01.fact922 fact867 fact805
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(RegularSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact905 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact911
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : ¬(NormalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact909 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact910
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact928
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space :=
    TopologyByExample.SplitOriginHewittCorkscrew.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : PreconnectedSpace TopologyByExample.SplitOriginHewittCorkscrew.Space :=
  propLogic3 _ _ fact878 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : PreconnectedSpace (sp20) :=
  propLogic70 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact912 fact879
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space :=
  propLogic41 _ _ _ fact879 fact817 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : TopologyByExample.PathPreconnectedSpace (sp20) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact897 fact881
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space :=
  propLogic108 _ _ _ _ fact879 fact821 fact797 (fun _ _ _ ↦
    «conditional_rule.connected-locally-arc-connected-hausdorff-implies-arc-connected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : TopologyByExample.ArcConnectedSpace (sp20) :=
  propLogic70 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact896 fact883
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : LocallyConnectedSpace (sp20) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact926 fact818
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : LocallyPathConnectedSpace (sp20) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact925 fact817
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : TopologyByExample.LocallyArcConnectedSpace (sp20) :=
  propLogic72 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact924 fact821
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition888 : Nontrivial TopologyByExample.SplitOriginHewittCorkscrew.Space := by
  have h1834 : Nontrivial TopologyByExample.SplitOriginHewittCorkscrew.Space := inferInstance
  exact h1834

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  have _h1835 : Nontrivial TopologyByExample.SplitOriginHewittCorkscrew.Space := condition888
  propLogic69 _ _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact912 fact879 Shared01.fact923
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact889 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(TopologyByExample.StronglyConnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact899
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact933
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RadialPlane)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact932
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact934
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact935
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact929
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : ¬(DiscreteTopology (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact915
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact907
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(TopologyByExample.CountablyMetacompactSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(CompactSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact903
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(ParacompactSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact922 fact867 Shared01.fact927
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

private theorem fact903 : TopologyByExample.HasClosedPoint (sp18) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : T0Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact867 Shared03.fact741 fact799
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : T0Space (sp3) :=
  propLogic72 _ _ _ _ _ fact903 Shared03.fact253 fact904 Shared03.fact248
    («conditional_rule.wedge-t0» (X := (sp18)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : T1Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact867 Shared03.fact735 fact798
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : T1Space (sp3) :=
  propLogic72 _ _ _ _ _ fact903 Shared03.fact253 fact906 Shared03.fact230
    («conditional_rule.wedge-t1» (X := (sp18)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : T2Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact867 Shared03.fact734 fact797
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : T2Space (sp3) :=
  propLogic72 _ _ _ _ _ fact903 Shared03.fact253 fact908 Shared03.fact226
    («conditional_rule.wedge-t2» (X := (sp18)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(T25Space (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 fact867 fact803 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : ¬(T25Space (sp3)) :=
  propLogic73 _ _ _ _ _ fact903 Shared03.fact253 fact910 («conditional_rule.wedge-urysohn» (X :=
    (sp18)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact249
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : ¬(RegularSpace TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic12 _ _ _ fact799 fact803 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(RegularSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 fact867 fact913 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(RegularSpace (sp3)) :=
  propLogic73 _ _ _ _ _ fact903 Shared03.fact253 fact914 («conditional_rule.wedge-regular» (X :=
    (sp18)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact250
    («conditional_rule.wedge-completely-regular» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(NormalSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact246 («conditional_rule.wedge-normal»
    (X := (sp18)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact247
    («conditional_rule.wedge-completely-normal» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact240
    («conditional_rule.wedge-perfectly-normal» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : PreconnectedSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact261 fact879
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : PreconnectedSpace (sp3) :=
  propLogic70 _ _ _ _ _ fact903 Shared03.fact253 fact920 Shared03.fact225
    («conditional_rule.wedge-connected» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : TopologyByExample.PathPreconnectedSpace (sp18) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact240 fact881
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact903 Shared03.fact253 fact922 Shared03.fact256
    («conditional_rule.wedge-path-connected» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : TopologyByExample.ArcConnectedSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact241 fact883
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : TopologyByExample.ArcConnectedSpace (sp3) :=
  propLogic70 _ _ _ _ _ fact903 Shared03.fact253 fact924 Shared03.fact229
    («conditional_rule.wedge-arc-connected» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : ¬(LocallyConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : ¬(LocallyConnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ fact903 Shared03.fact253 fact926
    («conditional_rule.wedge-locally-connected» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ fact903 Shared03.fact253 fact928
    («conditional_rule.wedge-locally-path-connected» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ fact903 Shared03.fact253 fact930
    («conditional_rule.wedge-locally-arc-connected» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  have _h1924 : Nontrivial TopologyByExample.SplitOriginHewittCorkscrew.Space := condition888
  propLogic69 _ _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact261 fact879 Shared01.fact267
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact932 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

private theorem condition934 : Nontrivial TopologyByExample.HewittCondensedRudinArc := by
  have h1927 : Nontrivial TopologyByExample.HewittCondensedRudinArc := inferInstance
  exact h1927

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  have _h1928 : Nontrivial TopologyByExample.HewittCondensedRudinArc := condition934
  propLogic69 _ _ _ _ _ _ fact903 Shared03.fact253 fact920 Shared03.fact225 fact933
    («conditional_rule.wedge-not-biconnected-left» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact935 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : TopologyByExample.StronglyConnectedSpace (sp18) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact867 Shared03.fact720 fact878
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : TopologyByExample.StronglyConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact903 Shared03.fact253 fact937 Shared03.fact224
    («conditional_rule.wedge-strongly-connected» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact258
    («conditional_rule.wedge-totally-disconnected» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact261
    («conditional_rule.wedge-totally-separated» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact263
    («conditional_rule.wedge-zero-dimensional» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact259
    («conditional_rule.wedge-scattered» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(DiscreteTopology (sp3)) :=
  propLogic71 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact251
    («conditional_rule.wedge-discrete» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact241
    («conditional_rule.wedge-metrizable» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact242
    («conditional_rule.wedge-completely-metrizable» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : ¬(TopologyByExample.CountablyMetacompactSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(CompactSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact238 («conditional_rule.wedge-compact»
    (X := (sp18)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(ParacompactSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact903 Shared03.fact253 Shared03.fact255
    («conditional_rule.wedge-paracompact» (X := (sp18)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : TopologyByExample.HasClosedPoint (sp13) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : T0Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact219 fact799
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : T0Space (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact1211 fact950 Shared03.fact1217 fact951
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : T1Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact209 fact798
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : T1Space (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact1211 fact950 Shared03.fact1218 fact953
    («conditional_rule.wedge-t1» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : T2Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact187 fact797
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : T2Space (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact1211 fact950 Shared03.fact1219 fact955
    («conditional_rule.wedge-t2» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ¬(T25Space (sp13)) :=
  propLogic74 _ _ _ _ _ Shared03.fact211 fact867 fact803 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ¬(T25Space (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact957 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact208
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1211 fact950 fact959
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(RegularSpace (sp13)) :=
  propLogic74 _ _ _ _ _ Shared03.fact211 fact867 fact913 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(RegularSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact961 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact194
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1211 fact950 fact963
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(NormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact201 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(NormalSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact965 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact202
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1211 fact950 fact967
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact217
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact969
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : PreconnectedSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact203 fact879
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : PreconnectedSpace (sp0) :=
  propLogic109 _ _ _ _ _ Shared03.fact1211 fact950 Shared03.fact1209 fact971
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : TopologyByExample.PathPreconnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact188 fact881
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact1211 fact950 Shared03.fact1214 fact973
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : TopologyByExample.ArcConnectedSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact189 fact883
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedBernsteinCone))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : TopologyByExample.ArcConnectedSpace (sp0) :=
  propLogic109 _ _ _ _ _ Shared03.fact1211 fact950 Shared03.fact1208 fact975
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : LocallyConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact197 fact818
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : LocallyConnectedSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact1211 fact950 Shared03.fact1213 fact977
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact979
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact981
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact220
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact983
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  propLogic12 _ _ _ fact954 fact984 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic12 _ _ _ fact954 fact984 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : TopologyByExample.StronglyConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact191 fact878
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : TopologyByExample.StronglyConnectedSpace (sp0) :=
  propLogic113 _ _ _ _ _ Shared03.fact1211 fact950 Shared03.fact1215 fact987
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact221
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact989
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact222
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact991
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact205
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact993
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact218
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact995 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : ¬(DiscreteTopology (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact206
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : ¬(DiscreteTopology (sp0)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1211 fact950 fact997 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact215
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact999 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact198
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1211 fact950 fact1001
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic111 _ _ _ _ _ Shared03.fact1211 fact950 Shared03.fact1210
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(CompactSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact196
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : ¬(CompactSpace (sp0)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1211 fact950 fact1004 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(ParacompactSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact216
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedBernsteinCone))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(ParacompactSpace (sp0)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1211 fact950 fact1006 («conditional_rule.wedge-paracompact»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) (Y := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : T0Space (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact248 fact799
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : T1Space (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact230 fact798
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : T2Space (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact226 fact797
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(T25Space (sp16)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact867 fact803 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact249
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(RegularSpace (sp16)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact867 fact913 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact250
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(NormalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact246 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact247
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact240
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : PreconnectedSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact225 fact879
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : TopologyByExample.PathPreconnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact256 fact881
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : TopologyByExample.ArcConnectedSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact229 fact883
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : LocallyConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact231 fact818
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : LocallyPathConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact227 fact817
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : TopologyByExample.LocallyArcConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact228 fact821
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  have _h2107 : Nontrivial TopologyByExample.SplitOriginHewittCorkscrew.Space := condition888
  propLogic69 _ _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact225 fact879 Shared03.fact254
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic1 _ _ fact1024 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : TopologyByExample.StronglyConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact224 fact878
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact258
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact261
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact263
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact259
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : ¬(DiscreteTopology (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact241
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact242
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : ¬(TopologyByExample.CountablyMetacompactSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(CompactSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact238
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(ParacompactSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact867 Shared03.fact255
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : T0Space (sp55) :=
  propLogic138 _ _ _ Shared02.fact839 Shared02.fact1115 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : T1Space (sp55) :=
  propLogic138 _ _ _ Shared02.fact799 Shared02.fact1105 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : T2Space (sp55) :=
  propLogic138 _ _ _ Shared02.fact798 Shared02.fact1097 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(T25Space (sp55)) :=
  propLogic100 _ _ _ Shared01.fact483 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  propLogic100 _ _ _ Shared01.fact484 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(RegularSpace (sp55)) :=
  propLogic100 _ _ _ Shared02.fact807 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(CompletelyRegularSpace (sp55)) :=
  propLogic100 _ _ _ Shared02.fact808 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(NormalSpace (sp55)) :=
  propLogic100 _ _ _ Shared02.fact809 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(CompletelyNormalSpace (sp55)) :=
  propLogic100 _ _ _ Shared02.fact810 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic100 _ _ _ Shared01.fact492 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

private theorem condition1048 : Nonempty TopologyByExample.KirchSpace := by
  have h2156 : Nonempty TopologyByExample.KirchSpace := inferInstance
  exact h2156

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(PreconnectedSpace (sp55)) :=
  have _h2157 : Nonempty TopologyByExample.KirchSpace := condition1048
  have _h2158 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  have _h2161 : Nonempty TopologyByExample.KirchSpace := condition1048
  have _h2162 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KirchSpace)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact1050 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(LocallyConnectedSpace (sp55)) :=
  propLogic97 _ _ _ Shared02.fact1126 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(LocallyPathConnectedSpace (sp55)) :=
  propLogic100 _ _ _ Shared02.fact828 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic100 _ _ _ Shared02.fact824 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic0 _ _ fact1049 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact1055 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h2177 : Nonempty TopologyByExample.KirchSpace := condition1048
  have _h2178 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : TopologyByExample.TotallyPathDisconnectedSpace (sp55) :=
  propLogic138 _ _ _ Shared02.fact800 Shared02.fact1121
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic100 _ _ _ Shared01.fact496 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic100 _ _ _ Shared01.fact497 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic100 _ _ _ Shared01.fact498 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  propLogic100 _ _ _ Shared02.fact836 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : ¬(DiscreteTopology (sp55)) :=
  propLogic100 _ _ _ Shared02.fact823 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic100 _ _ _ Shared01.fact472 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic100 _ _ _ Shared01.fact473 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : ¬(TopologyByExample.CountablyMetacompactSpace (sp55)) :=
  propLogic97 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : ¬(CompactSpace (sp55)) :=
  propLogic100 _ _ _ Shared01.fact471 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(ParacompactSpace (sp55)) :=
  propLogic100 _ _ _ Shared01.fact490 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : T0Space (sp15) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared02.fact1115 Shared03.fact999
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : T1Space (sp15) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared02.fact1105 Shared03.fact994
    («conditional_rule.wedge-t1» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : T2Space (sp15) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared02.fact1097 Shared03.fact1000
    («conditional_rule.wedge-t2» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : T25Space (sp15) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared02.fact1131 Shared03.fact1003
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : TopologyByExample.FunctionallyHausdorffSpace (sp15) :=
  propLogic109 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared02.fact1116 Shared03.fact979
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RudinDowker.Space))
    (Y := (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : RegularSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared02.fact1124 Shared03.fact992
    («conditional_rule.wedge-regular» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact974
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(NormalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact986
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact972
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact965
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(PreconnectedSpace (sp15)) :=
  propLogic111 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared02.fact1112
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(TopologyByExample.PathPreconnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact958
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact959
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : ¬(LocallyConnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact983
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact984
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinDowker.Space))
    (Y := (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact985
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RudinDowker.Space)) (Y
    := (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  propLogic0 _ _ fact1079 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic1 _ _ fact1085 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact997
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : TopologyByExample.TotallyPathDisconnectedSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared02.fact1121 Shared03.fact953
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact995
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RudinDowker.Space)) (Y
    := (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact1001
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact1004
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact996
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(DiscreteTopology (sp15)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact977
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact966
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact967
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RudinDowker.Space)) (Y
    := (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TopologyByExample.CountablyMetacompactSpace (sp15)) :=
  propLogic111 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared02.fact1114
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinDowker.Space)) (Y
    := (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(CompactSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact962
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(ParacompactSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared02.fact1118 Shared03.fact980 Shared03.fact988
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : T0Space (sp63) :=
  propLogic64 _ _ Shared02.fact1115 («conditional_rule.pathless-cone-t0» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : T1Space (sp63) :=
  propLogic64 _ _ Shared02.fact1105 («conditional_rule.pathless-cone-t1» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : T2Space (sp63) :=
  propLogic3 _ _ Shared02.fact1097 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : T25Space (sp63) :=
  propLogic64 _ _ Shared02.fact1131 («conditional_rule.pathless-cone-urysohn» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : TopologyByExample.FunctionallyHausdorffSpace (sp63) :=
  propLogic64 _ _ Shared02.fact1116 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : RegularSpace (sp63) :=
  propLogic64 _ _ Shared02.fact1124 («conditional_rule.pathless-cone-regular» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : CompletelyRegularSpace (sp63) :=
  propLogic3 _ _ Shared02.fact1107 (fun _ ↦ «conditional_rule.pathless-cone-completely-regular» (X
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(NormalSpace (sp63)) :=
  propLogic32 _ _ Shared02.fact1113 («conditional_rule.pathless-cone-normal-reflection» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : ¬(CompletelyNormalSpace (sp63)) :=
  propLogic28 _ _ Shared02.fact1100 («conditional_rule.pathless-cone-completely-normal-reflection»
    (X := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(PerfectlyNormalSpace (sp63)) :=
  propLogic28 _ _ Shared02.fact1101 («conditional_rule.pathless-cone-perfectly-normal-reflection»
    (X := (TopologyByExample.RudinDowker.Space)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard14
