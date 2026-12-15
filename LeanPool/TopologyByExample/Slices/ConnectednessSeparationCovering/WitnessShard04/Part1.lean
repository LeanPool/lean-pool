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
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
import LeanPool.TopologyByExample.Spaces.CWCompactLandmarks
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.DispersionTailOnePointNat
public import LeanPool.TopologyByExample.Spaces.DispersionTailSolomonScattered
public import LeanPool.TopologyByExample.Spaces.DoubleArrow
public import LeanPool.TopologyByExample.Spaces.DoubledBridgePoint
public import LeanPool.TopologyByExample.Spaces.ErdosNormExtension
public import LeanPool.TopologyByExample.Spaces.EverywhereDoubledLine
public import LeanPool.TopologyByExample.Spaces.FiniteSupportSequences
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.FreeUltrafilterTopology
public import LeanPool.TopologyByExample.Spaces.Gao
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.NonHausdorffBiconnectedAndDispersion
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.ScatteredDoubleSolomon
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SolomonVariantDouble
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
import LeanPool.TopologyByExample.Theorems.CompactHausdorffParacompactOrderTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
import LeanPool.TopologyByExample.Theorems.CompactPathlessCone
import LeanPool.TopologyByExample.Theorems.CompactnessVariants
import LeanPool.TopologyByExample.Theorems.ComplementTopologyDispersion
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
import LeanPool.TopologyByExample.Theorems.EverywhereDoubledArcs
import LeanPool.TopologyByExample.Theorems.EverywhereDoubledMetacompact
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.FilterAttachment
public import LeanPool.TopologyByExample.Theorems.FortSpaces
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
import LeanPool.TopologyByExample.Theorems.MultipleOriginArcs
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.PathlessCone
import LeanPool.TopologyByExample.Theorems.PolishBiconnectedDispersion
import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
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

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard04

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.DispersionCantorChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.EverywhereDoubledLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := (OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.EverywhereDoubledLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.DispersionCantorChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := (OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := (TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := (TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := (Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := (TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := (TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := (OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := (TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := (TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := (unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := (TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := (OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := (ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := (TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := (TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := (TopologyByExample.DispersionCantorChain) × (WithTopology
    Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := (TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology
    ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (ℝ × WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := (TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := (Bool) ⊕ (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := (ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := TopologyByExample.IndiscreteLoopBlowUp (Bool)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (OnePoint (WithDiscreteTopology ℝ)) × (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := TopologyByExample.ClosedExtension (Bool)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := OnePoint (WithDiscreteTopology ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := (Bool) ⊕ (WithTopology (ℝ) ⊤)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T1Space TopologyByExample.EverywhereDoubledLine :=
    TopologyByExample.EverywhereDoubledLine.t1Space

private theorem condition1 : Nonempty TopologyByExample.EverywhereDoubledLine := by
  have h3 : Nonempty TopologyByExample.EverywhereDoubledLine := inferInstance
  exact h3

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : TopologyByExample.HasClosedPoint TopologyByExample.EverywhereDoubledLine :=
  have _h4 : Nonempty TopologyByExample.EverywhereDoubledLine := condition1
  propLogic3 _ _ fact0 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : T0Space TopologyByExample.EverywhereDoubledLine :=
  propLogic3 _ _ fact0 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : T0Space (sp22) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 fact2 Shared01.fact727 fact3 («conditional_rule.wedge-t0»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : T1Space (sp22) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 fact2 Shared03.fact371 fact0 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.EverywhereDoubledLine :=
    TopologyByExample.EverywhereDoubledLine.pathPreconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.EverywhereDoubledLine) :=
    TopologyByExample.EverywhereDoubledLine.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(T2Space TopologyByExample.EverywhereDoubledLine) :=
  propLogic10 _ _ _ fact6 fact7 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(T2Space (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact8 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact10 : ¬(T25Space TopologyByExample.EverywhereDoubledLine) :=
  propLogic1 _ _ fact8 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact11 : ¬(T25Space (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact10 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.EverywhereDoubledLine) :=
  propLogic0 _ _ fact10 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact2 fact12
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(TopologyByExample.SemiregularSpace
    TopologyByExample.EverywhereDoubledLine) :=
    TopologyByExample.EverywhereDoubledLine.not_semiregularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(RegularSpace TopologyByExample.EverywhereDoubledLine) :=
  propLogic0 _ _ fact14 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(RegularSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact15 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(CompletelyRegularSpace TopologyByExample.EverywhereDoubledLine) :=
  propLogic0 _ _ fact15 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact2 fact17 («conditional_rule.wedge-completely-regular»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : TopologicalSpace.SeparableSpace TopologyByExample.EverywhereDoubledLine
    := TopologyByExample.EverywhereDoubledLine.separableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ∃ s : Set TopologyByExample.EverywhereDoubledLine, IsClosed s ∧
    IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s :=
    TopologyByExample.EverywhereDoubledLine.exists_closed_discrete_continuum_le

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(NormalSpace TopologyByExample.EverywhereDoubledLine) :=
  propLogic102 _ _ _ fact19 fact20 (fun _ h2 ↦ «conditional_rule.jones-lemma-implies-not-normal» (X
    := (TopologyByExample.EverywhereDoubledLine)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(NormalSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact21 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(CompletelyNormalSpace TopologyByExample.EverywhereDoubledLine) :=
  propLogic0 _ _ fact21 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact2 fact23 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.EverywhereDoubledLine) :=
    TopologyByExample.EverywhereDoubledLine.not_countablyMetacompactSpace

private theorem fact26 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.EverywhereDoubledLine) :=
  propLogic1 _ _ fact25 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(PerfectlyNormalSpace TopologyByExample.EverywhereDoubledLine) :=
  propLogic1 _ _ fact26 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact27 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : PreconnectedSpace TopologyByExample.EverywhereDoubledLine :=
  propLogic3 _ _ fact6 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : PreconnectedSpace (sp22) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 fact2 Shared03.fact383 fact29
    («conditional_rule.wedge-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : TopologyByExample.PathPreconnectedSpace (sp22) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 fact2 Shared03.fact397 fact6
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : ¬(TopologyByExample.ArcConnectedSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact2 fact7 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : ¬(LocallyConnectedSpace (sp22)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 fact2 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 fact2 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 fact2 Shared00.fact1056
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(Subsingleton TopologyByExample.EverywhereDoubledLine) :=
  propLogic1 _ _ fact7 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.EverywhereDoubledLine) :=
  propLogic48 _ _ _ fact6 fact36 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact37
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y
    := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  propLogic12 _ _ _ fact5 fact38 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic12 _ _ _ fact5 fact38 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.EverywhereDoubledLine) :=
    TopologyByExample.EverywhereDoubledLine.not_pseudocompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.EverywhereDoubledLine) :=
  propLogic1 _ _ fact41 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact42 («conditional_rule.wedge-strongly-connected»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(TotallyDisconnectedSpace TopologyByExample.EverywhereDoubledLine) :=
  propLogic9 _ _ _ fact29 fact36 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact44
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(TotallySeparatedSpace TopologyByExample.EverywhereDoubledLine) :=
  propLogic1 _ _ fact8 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact46 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.EverywhereDoubledLine :=
    TopologyByExample.EverywhereDoubledLine.locallyArcConnectedSpace

private theorem fact49 : ¬(IndiscreteTopology TopologyByExample.EverywhereDoubledLine) :=
  propLogic39 _ _ _ fact48 fact7 (fun _ _ ↦
    «conditional_rule.indiscrete-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(ZeroDimensionalSpace TopologyByExample.EverywhereDoubledLine) :=
  propLogic9 _ _ _ fact29 fact49 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact50 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.EverywhereDoubledLine) :=
  propLogic11 _ _ _ fact6 fact42 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact52 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(DiscreteTopology TopologyByExample.EverywhereDoubledLine) :=
  propLogic66 _ _ _ fact29 fact36 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(DiscreteTopology (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact2 fact54 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.EverywhereDoubledLine) :=
  propLogic0 _ _ fact8 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact56 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.EverywhereDoubledLine) :=
  propLogic0 _ _ fact56 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact2 fact58
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(TopologyByExample.CountablyMetacompactSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact2 fact25
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

private theorem fact61 : ¬(TopologyByExample.LocallyRelativelyCompactSpace
    TopologyByExample.EverywhereDoubledLine) :=
    TopologyByExample.EverywhereDoubledLine.not_locallyRelativelyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : ¬(CompactSpace TopologyByExample.EverywhereDoubledLine) :=
  propLogic0 _ _ fact61 (fun _ ↦ «conditional_rule.compact-implies-locally-relatively-compact» (X
    := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : ¬(CompactSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact2 fact62 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : ¬(ParacompactSpace TopologyByExample.EverywhereDoubledLine) :=
  propLogic1 _ _ fact26 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(ParacompactSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact2 fact64 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : TopologyByExample.ScatteredSpace
    TopologyByExample.DispersionTailSolomonScattered :=
    TopologyByExample.DispersionTailSolomonScattered.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : T0Space TopologyByExample.DispersionTailSolomonScattered :=
  propLogic4 _ _ fact66 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : T0Space (sp37) :=
  propLogic105 _ _ fact67 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DispersionTailSolomonScattered :=
    TopologyByExample.DispersionTailSolomonScattered.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : PreconnectedSpace TopologyByExample.DispersionTailSolomonScattered :=
  propLogic3 _ _ fact69 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : TopologyByExample.HasDispersionPoint
    TopologyByExample.DispersionTailSolomonScattered :=
    TopologyByExample.DispersionTailSolomonScattered.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : TopologyByExample.HasIsolatedPoint
    TopologyByExample.DispersionTailSolomonScattered :=
  propLogic221 _ _ _ fact66 fact71 (fun _ h2 ↦
    «conditional_rule.scattered-no-isolated-implies-not-dispersion-point» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
    TopologyByExample.DispersionTailSolomonScattered.not_pathPreconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic0 _ _ fact73 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(Subsingleton TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact74 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : ¬(T1Space TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic106 _ _ _ _ fact70 fact72 fact75 (fun _ _ _ ↦
    «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : ¬(T1Space (sp37)) :=
  propLogic107 _ _ fact76 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(T2Space TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact76 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(T2Space (sp37)) :=
  propLogic32 _ _ fact78 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(T25Space TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact78 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(T25Space (sp37)) :=
  propLogic107 _ _ fact80 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic12 _ _ _ fact69 fact75 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic107 _ _ fact82 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(R0Space TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic8 _ _ _ fact67 fact76 (fun _ _ ↦ «conditional_rule.r0-t0-implies-t1» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(RegularSpace TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact84 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(RegularSpace (sp37)) :=
  propLogic32 _ _ fact85 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

private theorem fact87 : ¬(IndiscreteTopology TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic0 _ _ fact73 (fun _ ↦ «conditional_rule.indiscrete-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(CompletelyRegularSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic2 _ _ _ fact69 fact87 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic107 _ _ fact88 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact73 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(NormalSpace TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic8 _ _ _ fact69 fact90 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(NormalSpace (sp37)) :=
  propLogic32 _ _ fact91 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(CompletelyNormalSpace TopologyByExample.DispersionTailSolomonScattered)
    :=
  propLogic0 _ _ fact91 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic32 _ _ fact93 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
    TopologyByExample.DispersionTailSolomonScattered.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact95 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(PerfectlyNormalSpace TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact96 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic13 _ _ fact97 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : TopologyByExample.PathPreconnectedSpace (sp37) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : PreconnectedSpace (sp37) :=
  propLogic3 _ _ fact99 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : TopologyByExample.ArcConnectedSpace (sp37) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(LocallyConnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic11 _ _ _ fact71 fact73 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(LocallyConnectedSpace (sp37)) :=
  propLogic32 _ _ fact102 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : ¬(LocallyPathConnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact102 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic32 _ _ fact104 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic0 _ _ fact105 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp37)))

private theorem condition107 : Nonempty TopologyByExample.DispersionTailSolomonScattered := by
  have h186 : Nonempty TopologyByExample.DispersionTailSolomonScattered := inferInstance
  exact h186

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  have _h187 : Nonempty TopologyByExample.DispersionTailSolomonScattered := condition107
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic1 _ _ fact108 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  have _h192 : Nonempty TopologyByExample.DispersionTailSolomonScattered := condition107
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic1 _ _ fact77 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic1 _ _ fact77 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic1 _ _ fact79 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(ZeroDimensionalSpace (sp37)) :=
  have _h201 : Nonempty TopologyByExample.DispersionTailSolomonScattered := condition107
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  have _h204 : Nonempty TopologyByExample.DispersionTailSolomonScattered := condition107
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic0 _ _ fact97 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic32 _ _ fact116 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(DiscreteTopology (sp37)) :=
  propLogic0 _ _ fact117 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic0 _ _ fact116 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic32 _ _ fact119 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TopologyByExample.CountablyMetacompactSpace (sp37)) :=
  propLogic107 _ _ fact95 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(CountablyCompactSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic0 _ _ fact96 (fun _ ↦ «conditional_rule.countably-compact-implies-countably-paracompact»
    (X := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(CompactSpace TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic0 _ _ fact122 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(CompactSpace (sp37)) :=
  propLogic32 _ _ fact123 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(ParacompactSpace TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact96 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : ¬(ParacompactSpace (sp37)) :=
  propLogic13 _ _ fact125 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : TopologyByExample.HasClosedPoint (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : ¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic73 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact342 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(T0Space (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact127 fact129 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic73 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact343 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(T1Space (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact127 fact131 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic73 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact344 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(T2Space (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact127 fact133 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic73 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact345 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : ¬(T25Space (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact127 fact135 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic114 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact346
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic122 _ _ _ _ _ Shared02.fact63 fact127 fact137
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : TotallySeparatedSpace TopologyByExample.DoubleArrow :=
    TopologyByExample.DoubleArrow.instTotallySeparatedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : T2Space TopologyByExample.DoubleArrow :=
  propLogic3 _ _ fact139 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ∃ o : CompleteLinearOrder TopologyByExample.DoubleArrow, letI := o;
    OrderTopology TopologyByExample.DoubleArrow :=
    TopologyByExample.DoubleArrow.exists_completeLinearOrder_orderTopology

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : CompactSpace TopologyByExample.DoubleArrow := by
  infer_instance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : WeaklyLocallyCompactSpace TopologyByExample.DoubleArrow :=
  propLogic4 _ _ fact142 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : RegularSpace TopologyByExample.DoubleArrow :=
  propLogic5 _ _ _ fact140 fact143 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : RegularSpace ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact144 Shared02.fact1027 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : RegularSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic4 _ _ fact145 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic72 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact360 fact146
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : RegularSpace (sp0) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact68 fact147
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact149 : TopologyByExample.RealcompactSpace TopologyByExample.DoubleArrow :=
  propLogic6 _ _ _ fact142 fact140 (fun _ _ ↦
    «conditional_rule.compact-hausdorff-implies-realcompact» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : CompletelyRegularSpace TopologyByExample.DoubleArrow :=
  propLogic3 _ _ fact149 (fun _ ↦ «conditional_rule.realcompact-implies-completely-regular» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : CompletelyRegularSpace ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact150 Shared02.fact1028 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : CompletelyRegularSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic105 _ _ fact151 («conditional_rule.uniform-cone-completely-regular» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic70 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact329 fact152
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : CompletelyRegularSpace (sp0) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact57 fact153
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : NormalSpace TopologyByExample.DoubleArrow :=
  propLogic6 _ _ _ fact142 fact140 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : NormalSpace ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact155 Shared02.fact1047 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact157 : CountablyCompactSpace TopologyByExample.DoubleArrow :=
  propLogic4 _ _ fact142 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.DoubleArrow :=
  propLogic4 _ _ fact157 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.DoubleArrow)))

private theorem fact159 : TopologyByExample.CountablyParacompactSpace
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact158 Shared02.fact1030 («conditional_rule.sum-countably-paracompact» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : NormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic80 _ _ _ fact156 fact159 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic72 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact354 fact160
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : NormalSpace (sp0) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact54 fact161
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ∃ o : LinearOrder TopologyByExample.DoubleArrow, @OrderTopology
    TopologyByExample.DoubleArrow _ o.toPreorder := by
  exact ⟨inferInstance, inferInstance⟩

private theorem fact164 : FirstCountableTopology TopologyByExample.DoubleArrow :=
    TopologyByExample.DoubleArrow.instFirstCountableTopology

private theorem fact165 : TopologyByExample.HereditarilyParacompactSpace
    TopologyByExample.DoubleArrow :=
  letI : CompactSpace DoubleArrow := fact142
  letI : FirstCountableTopology DoubleArrow := fact164
  CompactHausdorff.compact_linearlyOrderable_firstCountable_hereditarilyParacompact fact163

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : TopologicalSpace.SeparableSpace TopologyByExample.DoubleArrow :=
    TopologyByExample.DoubleArrow.instSeparableSpace

private theorem fact167 : ∀ S : Set (Set TopologyByExample.DoubleArrow), (∀ s ∈ S, IsOpen s ∧
    s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
  propLogic3 _ _ fact166 (fun _ ↦ «conditional_rule.separable-implies-countable-chain-condition» (X
    := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : T1Space TopologyByExample.DoubleArrow :=
  propLogic3 _ _ fact140 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : PerfectlyNormalSpace TopologyByExample.DoubleArrow :=
  propLogic222 _ _ _ _ _ fact165 fact167 fact155 fact168 (fun _ h2 _ _ ↦
    «conditional_rule.hereditarily-paracompact-ccc-normal-t1-implies-perfectly-normal» (X :=
    (TopologyByExample.DoubleArrow)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : PerfectlyNormalSpace ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact169 Shared02.fact1025 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : PerfectlyNormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic14 _ _ fact170 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : CompletelyNormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic3 _ _ fact171 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic70 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact327 fact172
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : CompletelyNormalSpace (sp0) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact53 fact173
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact50
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : PreconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic3 _ _ fact176 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic70 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact335 fact177
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : PreconnectedSpace (sp0) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact41 fact178
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic72 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact358 fact176
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic123 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact43 fact180
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic70 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact315 fact182
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : TopologyByExample.ArcConnectedSpace (sp0) :=
  propLogic121 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact44 fact183
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : TotallyDisconnectedSpace TopologyByExample.DoubleArrow :=
  propLogic3 _ _ fact139 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(SecondCountableTopology TopologyByExample.DoubleArrow) :=
    TopologyByExample.DoubleArrow.not_secondCountableTopology

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.DoubleArrow) :=
  propLogic38 _ _ _ fact166 fact186 (fun _ _ ↦
    «conditional_rule.separable-metrizable-implies-second-countable» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(DiscreteTopology TopologyByExample.DoubleArrow) :=
  propLogic0 _ _ fact187 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(LocallyConnectedSpace TopologyByExample.DoubleArrow) :=
  propLogic39 _ _ _ fact185 fact188 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : ¬(LocallyConnectedSpace ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic100 _ _ _ fact189 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact191 : ¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic32 _ _ fact190 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic74 _ _ _ _ _ Shared01.fact347 fact128 fact191
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(LocallyConnectedSpace (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact127 fact192
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic73 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact322
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact127 fact194
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic73 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact348
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic125 _ _ _ _ _ Shared02.fact63 fact127 fact196
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact198 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic1 _ _ Shared01.fact362 (fun _ ↦
    «conditional_rule.ultraconnected-implies-strongly-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

private theorem fact199 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic73 _ _ _ _ _ Shared01.fact347 fact128 fact198 («conditional_rule.wedge-ultraconnected»
    (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact200 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic141 _ _ _ _ fact180 fact194 fact199 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) (h3 := h3))

private theorem condition201 : Nontrivial TopologyByExample.Balogh.Arcs := by
  have h367 : Nontrivial TopologyByExample.Balogh.Arcs := inferInstance
  exact h367

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  have _h368 : Nontrivial TopologyByExample.Balogh.Arcs := condition201
  propLogic69 _ _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact41 fact178 fact200
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic1 _ _ fact202 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact70
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact72
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact71
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact73
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact75
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact69
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(DiscreteTopology (sp0)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact59 («conditional_rule.wedge-discrete»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact51
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact52
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact45
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : ¬(CompactSpace (sp0)) :=
  propLogic150 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact48 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(ParacompactSpace (sp0)) :=
  propLogic124 _ _ _ _ _ Shared02.fact63 fact127 Shared02.fact67
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : T0Space TopologyByExample.DoubleArrow :=
  propLogic3 _ _ fact168 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : T0Space ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact217 Shared02.fact1055 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : T0Space (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic105 _ _ fact218 («conditional_rule.uniform-cone-t0» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact128 Shared03.fact941 fact219
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : T0Space (sp2) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact60 fact220
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : T1Space ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact168 Shared02.fact1038 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : T1Space (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic105 _ _ fact222 («conditional_rule.uniform-cone-t1» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : T1Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact128 Shared00.fact657 fact223
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : T1Space (sp2) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact55 fact224
    («conditional_rule.wedge-t1» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : T2Space ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact140 Shared02.fact1046 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : T2Space (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic4 _ _ fact226 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

private theorem fact228 : T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact128 Shared01.fact890 fact227
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : T2Space (sp2) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact40 fact228
    («conditional_rule.wedge-t2» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : T25Space TopologyByExample.DoubleArrow :=
  propLogic4 _ _ fact139 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : T25Space ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact230 Shared02.fact1057 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : T25Space (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic105 _ _ fact231 («conditional_rule.uniform-cone-urysohn» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : T25Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact128 Shared00.fact666 fact232
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : T25Space (sp2) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact74 fact233
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.DoubleArrow :=
  propLogic3 _ _ fact139 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact235 Shared02.fact1036 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic105 _ _ fact236 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact128 Shared00.fact636 fact237
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : TopologyByExample.FunctionallyHausdorffSpace (sp2) :=
  propLogic152 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact61 fact238
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact240 : RegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact128 Shared02.fact506 fact146
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : RegularSpace (sp2) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact68 fact240
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact242 : CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact128 Shared02.fact488 fact152
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : CompletelyRegularSpace (sp2) :=
  propLogic152 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact57 fact242
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact244 : NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact128 Shared03.fact468 fact160
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : NormalSpace (sp2) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact54 fact244
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact246 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact128 Shared03.fact429 fact172
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : CompletelyNormalSpace (sp2) :=
  propLogic152 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact53 fact246
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact50
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact249 : PreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact128 Shared03.fact437 fact177
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : PreconnectedSpace (sp2) :=
  propLogic152 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact41 fact249
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact251 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact128 Shared03.fact455 fact176
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic151 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact43 fact251
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact253 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact128 Shared03.fact454 fact182
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : TopologyByExample.ArcConnectedSpace (sp2) :=
  propLogic152 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact44 fact253
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact255 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact128 fact191
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(LocallyConnectedSpace (sp2)) :=
  propLogic154 _ _ _ _ _ Shared02.fact63 fact216 fact255
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact257 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact128 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic154 _ _ _ _ _ Shared02.fact63 fact216 fact257
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

private theorem fact259 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact128 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic154 _ _ _ _ _ Shared02.fact63 fact216 fact259
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition261 : Nonempty TopologyByExample.PseudoArcConstruction.Space := by
  have h492 : Nonempty TopologyByExample.PseudoArcConstruction.Space := inferInstance
  exact h492

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition262 : Nonempty ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) := by
  have h493 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  let : Nonempty TopologyByExample.PseudoArcConstruction.Space := h493
  have h491 : Nonempty ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) := inferInstance
  exact h491

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  have _h494 : Nonempty ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) := condition262
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

private theorem fact264 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic1 _ _ fact263 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem condition265 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := by
  have h497 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h497

private theorem fact266 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) :=
  have _h498 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition265
  propLogic69 _ _ _ _ _ _ Shared03.fact408 fact128 Shared03.fact437 fact177 fact264
    («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

private theorem fact267 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic1 _ _ fact266 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  have _h501 : Nontrivial TopologyByExample.Balogh.Arcs := condition201
  propLogic69 _ _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact41 fact249 fact267
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact268 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact70
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact72
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y
    := (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact71
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact73
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact75
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact69
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(DiscreteTopology (sp2)) :=
  propLogic156 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact59 («conditional_rule.wedge-discrete»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact51
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic156 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact52
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(TopologyByExample.CountablyMetacompactSpace (sp2)) :=
  propLogic156 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact45
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(CompactSpace (sp2)) :=
  propLogic156 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact48 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.Balogh.Arcs)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(ParacompactSpace (sp2)) :=
  propLogic153 _ _ _ _ _ Shared02.fact63 fact216 Shared02.fact67
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Balogh.Arcs)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : T0Space (sp13) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact2 Shared03.fact941 fact3 («conditional_rule.wedge-t0»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : T1Space (sp13) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact2 Shared00.fact657 fact0 («conditional_rule.wedge-t1»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : ¬(T2Space (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact8 («conditional_rule.wedge-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : ¬(T25Space (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact10 («conditional_rule.wedge-urysohn» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact2 fact12
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : ¬(RegularSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact15 («conditional_rule.wedge-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact2 fact17 («conditional_rule.wedge-completely-regular»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(NormalSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact21 («conditional_rule.wedge-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact2 fact23 («conditional_rule.wedge-completely-normal»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact27 («conditional_rule.wedge-perfectly-normal»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : PreconnectedSpace (sp13) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact2 Shared03.fact437 fact29
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : TopologyByExample.PathPreconnectedSpace (sp13) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact2 Shared03.fact455 fact6
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact2 fact7 («conditional_rule.wedge-arc-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : LocallyPathConnectedSpace TopologyByExample.EverywhereDoubledLine :=
  propLogic4 _ _ fact48 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : LocallyConnectedSpace TopologyByExample.EverywhereDoubledLine :=
  propLogic3 _ _ fact295 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : LocallyConnectedSpace (sp13) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact2 Shared03.fact417 fact296
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact2 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact2 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.EverywhereDoubledLine) :=
  propLogic8 _ _ _ fact6 fact42 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.EverywhereDoubledLine) :=
  propLogic1 _ _ fact300 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact302 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  have _h570 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition265
  propLogic69 _ _ _ _ _ _ Shared03.fact408 fact2 Shared03.fact437 fact29 fact301
    («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic1 _ _ fact302 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : ¬(TopologyByExample.StronglyConnectedSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact42 («conditional_rule.wedge-strongly-connected»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact37
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact44
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact46 («conditional_rule.wedge-totally-separated»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact50 («conditional_rule.wedge-zero-dimensional»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact52 («conditional_rule.wedge-scattered» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(DiscreteTopology (sp13)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact2 fact54 («conditional_rule.wedge-discrete» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact56 («conditional_rule.wedge-metrizable» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact2 fact58
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(TopologyByExample.CountablyMetacompactSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact2 fact25
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(CompactSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact2 fact62 («conditional_rule.wedge-compact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(ParacompactSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact2 fact64 («conditional_rule.wedge-paracompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : T0Space (sp11) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 fact2 Shared03.fact291 fact3 («conditional_rule.wedge-t0»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : T1Space (sp11) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 fact2 Shared03.fact271 fact0 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : ¬(T2Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact8 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(T25Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact10 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact273 fact2 fact12
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : ¬(RegularSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact15 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact273 fact2 fact17 («conditional_rule.wedge-completely-regular»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : ¬(NormalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact21 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : ¬(CompletelyNormalSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact273 fact2 fact23 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact27 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : PreconnectedSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared03.fact273 fact2 Shared03.fact280 fact29
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : TopologyByExample.PathPreconnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 fact2 Shared03.fact289 fact6
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y
    := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact273 fact2 fact7 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : LocallyConnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 fact2 Shared03.fact288 fact296
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact330 : LocallyPathConnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 fact2 Shared03.fact285 fact295
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic149 _ _ _ _ _ Shared03.fact273 fact2 Shared03.fact277
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

private theorem condition332 : Nontrivial TopologyByExample.HewittStarDoubledCircle := by
  have h631 : Nontrivial TopologyByExample.HewittStarDoubledCircle := inferInstance
  exact h631

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  have _h632 : Nontrivial TopologyByExample.HewittStarDoubledCircle := condition332
  propLogic110 _ _ _ _ _ _ Shared03.fact273 fact2 Shared03.fact280 fact29 fact301
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact333 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact42 («conditional_rule.wedge-strongly-connected»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact37
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact44
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact46 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact50 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact52 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(DiscreteTopology (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact273 fact2 fact54 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact56 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact273 fact2 fact58
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(TopologyByExample.CountablyMetacompactSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact273 fact2 fact25
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(CompactSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared03.fact273 fact2 fact62 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(ParacompactSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 fact2 fact64 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(T0Space (sp5)) :=
  propLogic149 _ _ _ _ _ Shared00.fact748 fact2 Shared00.fact757 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : ¬(T1Space (sp5)) :=
  propLogic149 _ _ _ _ _ Shared00.fact748 fact2 Shared00.fact758 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(T2Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact8 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : ¬(T25Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact10 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact2 fact12
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(RegularSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact15 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact2 fact17 («conditional_rule.wedge-completely-regular»
    (X := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : ¬(NormalSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact21 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact2 fact23 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact27 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : PreconnectedSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared00.fact748 fact2 Shared00.fact747 fact29
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 fact2 Shared00.fact755 fact6
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact2 fact7 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : LocallyConnectedSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 fact2 Shared00.fact752 fact296
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : LocallyPathConnectedSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 fact2 Shared00.fact754 fact295
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : TopologyByExample.LocallyArcConnectedSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared00.fact748 fact2 Shared00.fact750 fact48
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  propLogic196 _ _ _ fact347 fact355 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp5)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact42 («conditional_rule.wedge-strongly-connected»
    (X := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic8 _ _ _ fact360 fact364 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact37
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact44
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact46 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact50 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact52 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(DiscreteTopology (sp5)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact2 fact54 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact56 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact2 fact58
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : ¬(TopologyByExample.CountablyMetacompactSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact2 fact25
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval)))) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(CompactSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared00.fact748 fact2 fact62 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : ¬(ParacompactSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared00.fact748 fact2 fact64 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : T0Space (sp15) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact2 Shared01.fact755 fact3 («conditional_rule.wedge-t0»
    (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(T1Space (sp15)) :=
  propLogic149 _ _ _ _ _ Shared01.fact757 fact2 Shared01.fact764 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(T2Space (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact8 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(T25Space (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact10 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact2 fact12
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(RegularSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact15 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact2 fact17 («conditional_rule.wedge-completely-regular»
    (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(NormalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact21 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact2 fact23 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact27 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : PreconnectedSpace (sp15) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 fact2 Shared01.fact747 fact29
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : TopologyByExample.PathPreconnectedSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact2 Shared01.fact746 fact6
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact2 fact7 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : LocallyConnectedSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact2 Shared01.fact759 fact296
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : LocallyPathConnectedSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact2 Shared01.fact760 fact295
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : TopologyByExample.LocallyArcConnectedSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact2 Shared01.fact730 fact48
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact42 («conditional_rule.wedge-strongly-connected»
    (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  propLogic8 _ _ _ fact388 fact393 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic8 _ _ _ fact390 fact393 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact37
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact44
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact46 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact50 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact52 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : ¬(DiscreteTopology (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact2 fact54 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact56 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact2 fact58
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : ¬(TopologyByExample.CountablyMetacompactSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact2 fact25
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(CompactSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact2 fact62 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(ParacompactSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact2 fact64 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.EverywhereDoubledLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : T0Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact118 Shared03.fact248
    («conditional_rule.wedge-t0» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : T1Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact106 Shared03.fact230
    («conditional_rule.wedge-t1» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(T2Space (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact94
    («conditional_rule.wedge-t2» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(T25Space (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact121
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact105
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(RegularSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact117
    («conditional_rule.wedge-regular» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(CompletelyRegularSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact101
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(NormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact93
    («conditional_rule.wedge-normal» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact97
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact116
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : PreconnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact102 Shared03.fact225
    («conditional_rule.wedge-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(TopologyByExample.PathPreconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact115
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact89
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(LocallyConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact112
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact114
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact111
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition423 : Nontrivial TopologyByExample.DispersionCantorChain := by
  have h813 : Nontrivial TopologyByExample.DispersionCantorChain := inferInstance
  exact h813

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  have _h814 : Nontrivial TopologyByExample.DispersionCantorChain := condition423
  propLogic69 _ _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact102 Shared03.fact225
    Shared03.fact254 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact424 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : TopologyByExample.StronglyConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact91 Shared03.fact224
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic74 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact119
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact120
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact122
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact103
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(DiscreteTopology (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact104
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact95
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact96
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(TopologyByExample.CountablyMetacompactSpace (sp10)) :=
  propLogic71 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : ¬(CompactSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact86
    («conditional_rule.wedge-compact» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(ParacompactSpace (sp10)) :=
  propLogic74 _ _ _ _ _ Shared03.fact108 Shared03.fact253 Shared03.fact255
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

private theorem condition438 : Nonempty TopologyByExample.Gao.Space := by
  have h843 : Nonempty TopologyByExample.Gao.Space := inferInstance
  exact h843

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition439 : Nonempty (WithTopology Bool ⊤) := by
  have h846 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h846
  have h845 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h846
    exact (inferInstance))
  exact h845

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : ¬(T0Space (sp63)) :=
  have _h844 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h847 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : ¬(T1Space (sp63)) :=
  have _h850 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h851 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact318 («conditional_rule.product-t1» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(T2Space (sp63)) :=
  have _h854 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h855 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact308 («conditional_rule.product-t2» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(T25Space (sp63)) :=
  have _h858 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h859 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact322 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp63)) :=
  have _h862 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h863 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact304 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(RegularSpace (sp63)) :=
  have _h866 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h867 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact315 («conditional_rule.product-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(CompletelyRegularSpace (sp63)) :=
  have _h870 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h871 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact296 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : NormalSpace (sp63) :=
  have _h874 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic45 _ _ _ Shared03.fact596 Shared02.fact310 («conditional_rule.product-indiscrete-normal»
    (X := (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(CompletelyNormalSpace (sp63)) :=
  have _h877 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic28 _ _ Shared02.fact293 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(PerfectlyNormalSpace (sp63)) :=
  have _h880 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic28 _ _ Shared02.fact312 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : PreconnectedSpace (sp63) :=
  propLogic5 _ _ _ Shared02.fact299 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : TopologyByExample.PathPreconnectedSpace (sp63) :=
  propLogic5 _ _ _ Shared02.fact298 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (WithTopology Bool ⊤)))

private theorem fact452 : Countable (sp63) :=
  propLogic5 _ _ _ Shared02.fact300 Shared03.fact595 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(DiscreteTopology (sp63)) :=
  have _h891 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic28 _ _ Shared02.fact302 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

private theorem fact454 : ¬(Subsingleton (sp63)) :=
  propLogic1 _ _ fact453 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic12 _ _ _ fact452 fact454 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : LocallyConnectedSpace (sp63) :=
  propLogic5 _ _ _ Shared02.fact289 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : ¬(LocallyPathConnectedSpace (sp63)) :=
  have _h898 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h899 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact290 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact457 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  propLogic167 _ _ _ Shared02.fact303 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic1 _ _ fact459 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : TopologyByExample.StronglyConnectedSpace (sp63) :=
  propLogic5 _ _ _ Shared02.fact294 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.Gao.Space)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  have _h910 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h911 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact320 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : ¬(TotallyDisconnectedSpace (sp63)) :=
  have _h914 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h915 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact319 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : ¬(TotallySeparatedSpace (sp63)) :=
  have _h918 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h919 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact321 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : ¬(ZeroDimensionalSpace (sp63)) :=
  have _h922 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h923 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact323 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  have _h926 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h927 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact316 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  have _h930 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h931 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact309 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  have _h934 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h935 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact291 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : ¬(TopologyByExample.CountablyMetacompactSpace (sp63)) :=
  have _h938 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic28 _ _ Shared02.fact284 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : ¬(CompactSpace (sp63)) :=
  have _h941 : Nonempty TopologyByExample.Gao.Space := condition438
  have _h942 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared02.fact287 («conditional_rule.product-compact» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : ¬(ParacompactSpace (sp63)) :=
  have _h945 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic28 _ _ Shared02.fact311 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.Gao.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.Gao.Space) :=
  propLogic12 _ _ _ Shared02.fact300 Shared02.fact303 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.Gao.Space) :=
  propLogic1 _ _ Shared02.fact283 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : T0Space (sp65) :=
  propLogic5 _ _ _ Shared01.fact103 Shared02.fact317 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.Gao.Space)))

private theorem condition475 : Nonempty (CofiniteTopology ℝ) := by
  have h955 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  have h956 : Uncountable ℝ := (by
    let X := ℝ
    let h_continuum := h955
    exact (TopologyByExample.CofiniteTopology.uncountable_of_continuum_le h_continuum))
  let : Uncountable ℝ := h956
  have h957 : Infinite ℝ := (by
    let X := ℝ
    let h_continuum := h955
    let h_uncountable := h956
    exact (inferInstance))
  let : Infinite ℝ := h957
  have h954 : Nonempty (CofiniteTopology ℝ) := (by
    let X := ℝ
    let h_continuum := h955
    let h_uncountable := h956
    let h_infinite := h957
    exact (inferInstance))
  exact h954

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(T1Space (sp65)) :=
  have _h958 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h959 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic97 _ _ _ Shared02.fact318 («conditional_rule.product-t1» (X := (CofiniteTopology ℝ)) (Y
    := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : ¬(T2Space (sp65)) :=
  have _h962 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h963 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact90 («conditional_rule.product-t2» (X := (CofiniteTopology ℝ)) (Y
    := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : ¬(T25Space (sp65)) :=
  have _h966 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h967 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact104 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  have _h970 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h971 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact112 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(RegularSpace (sp65)) :=
  have _h974 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h975 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact105 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(CompletelyRegularSpace (sp65)) :=
  have _h978 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h979 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact106 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : ¬(NormalSpace (sp65)) :=
  have _h982 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic28 _ _ Shared01.fact101 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : ¬(CompletelyNormalSpace (sp65)) :=
  have _h985 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic28 _ _ Shared01.fact102 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : ¬(PerfectlyNormalSpace (sp65)) :=
  have _h988 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic28 _ _ Shared01.fact121 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : PreconnectedSpace (sp65) :=
  propLogic5 _ _ _ Shared01.fact107 Shared02.fact299 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : TopologyByExample.PathPreconnectedSpace (sp65) :=
  propLogic5 _ _ _ Shared01.fact120 Shared02.fact298 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : TopologyByExample.ArcConnectedSpace (sp65) :=
  propLogic130 _ _ _ _ Shared02.fact297 Shared01.fact87 Shared01.fact125
    («conditional_rule.product-arc-connected-ultraconnected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : LocallyConnectedSpace (sp65) :=
  propLogic5 _ _ _ Shared01.fact117 Shared02.fact289 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(LocallyPathConnectedSpace (sp65)) :=
  have _h999 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h1000 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic97 _ _ _ Shared02.fact290 («conditional_rule.product-locally-path-connected» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact489 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic167 _ _ _ Shared01.fact122 Shared02.fact303
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℝ)) (Y
    := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact491 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : TopologyByExample.StronglyConnectedSpace (sp65) :=
  propLogic5 _ _ _ Shared01.fact94 Shared02.fact294 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  have _h1011 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h1012 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact125 («conditional_rule.product-totally-path-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : ¬(TotallyDisconnectedSpace (sp65)) :=
  have _h1015 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h1016 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact124 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(TotallySeparatedSpace (sp65)) :=
  have _h1019 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h1020 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact126 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(ZeroDimensionalSpace (sp65)) :=
  have _h1023 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h1024 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact127 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  have _h1027 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h1028 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact123 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(DiscreteTopology (sp65)) :=
  have _h1031 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic28 _ _ Shared01.fact111 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  have _h1034 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h1035 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact91 («conditional_rule.product-metrizable» (X := (CofiniteTopology
    ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  have _h1038 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h1039 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic100 _ _ _ Shared01.fact92 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(TopologyByExample.CountablyMetacompactSpace (sp65)) :=
  have _h1042 : Nonempty (CofiniteTopology ℝ) := condition475
  propLogic28 _ _ Shared02.fact284 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(CompactSpace (sp65)) :=
  have _h1045 : Nonempty (CofiniteTopology ℝ) := condition475
  have _h1046 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic97 _ _ _ Shared02.fact287 («conditional_rule.product-compact» (X := (CofiniteTopology
    ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(ParacompactSpace (sp65)) :=
  have _h1049 : Nonempty (CofiniteTopology ℝ) := condition475
  propLogic28 _ _ Shared02.fact311 («conditional_rule.product-paracompact-second-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : T0Space (sp58) :=
  propLogic26 _ _ Shared02.fact317 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(T1Space (sp58)) :=
  have _h1054 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(T2Space (sp58)) :=
  have _h1057 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(T25Space (sp58)) :=
  propLogic1 _ _ fact507 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  propLogic0 _ _ fact508 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(RegularSpace (sp58)) :=
  have _h1064 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(CompletelyRegularSpace (sp58)) :=
  propLogic0 _ _ fact510 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp58)))

private theorem fact512 : TopologyByExample.UltraconnectedSpace (sp58) :=
  propLogic26 _ _ Shared02.fact297 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : NormalSpace (sp58) :=
  propLogic3 _ _ fact512 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp58)))

private theorem fact514 : PreirreducibleSpace (sp58) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.Gao.Space)))

private theorem fact515 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp58)) :=
  propLogic23 _ _ Shared02.fact292 («conditional_rule.closed-extension-hereditarily-connected» (X
    := (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : ¬(CompletelyNormalSpace (sp58)) :=
  propLogic2 _ _ _ fact514 fact515 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(PerfectlyNormalSpace (sp58)) :=
  have _h1079 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : TopologyByExample.PathPreconnectedSpace (sp58) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : PreconnectedSpace (sp58) :=
  propLogic3 _ _ fact518 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  have _h1086 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : LocallyPathConnectedSpace (sp58) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : LocallyConnectedSpace (sp58) :=
  propLogic3 _ _ fact521 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  have _h1093 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic223 _ _ _ Shared02.fact299 Shared02.fact283
    («conditional_rule.closed-extension-biconnected-reflection» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic62 _ _ Shared02.fact319 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : TopologyByExample.StronglyConnectedSpace (sp58) :=
  propLogic4 _ _ fact514 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  propLogic1 _ _ fact506 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(TotallyDisconnectedSpace (sp58)) :=
  have _h1104 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : ¬(TotallySeparatedSpace (sp58)) :=
  have _h1107 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(ZeroDimensionalSpace (sp58)) :=
  have _h1110 : Nonempty TopologyByExample.Gao.Space := condition438
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic23 _ _ Shared02.fact316 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : ¬(DiscreteTopology (sp58)) :=
  propLogic0 _ _ fact530 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  propLogic0 _ _ fact507 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : Countable (sp58) :=
  propLogic26 _ _ Shared02.fact300 («conditional_rule.closed-extension-countable» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  propLogic8 _ _ _ fact534 fact531 (fun _ _ ↦
    «conditional_rule.completely-metrizable-countable-implies-scattered» (X := (sp58)))

private theorem fact536 : ¬(CountablyCompactSpace (sp58)) :=
  propLogic23 _ _ Shared02.fact286 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(TopologyByExample.CountablyMetacompactSpace (sp58)) :=
  propLogic7 _ _ _ fact512 fact536 (fun _ _ ↦
    «conditional_rule.ultraconnected-countably-metacompact-implies-countably-compact» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(CompactSpace (sp58)) :=
  propLogic23 _ _ Shared02.fact287 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.Gao.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TopologyByExample.CountablyParacompactSpace (sp58)) :=
  propLogic39 _ _ _ fact514 fact536 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(ParacompactSpace (sp58)) :=
  propLogic1 _ _ fact539 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : T0Space (sp16) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact860 Shared01.fact814
    («conditional_rule.wedge-t0» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : T1Space (sp16) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact828 Shared01.fact815
    («conditional_rule.wedge-t1» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : T2Space (sp16) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact827 Shared01.fact816
    («conditional_rule.wedge-t2» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : T25Space (sp16) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact875 Shared01.fact820
    («conditional_rule.wedge-urysohn» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : TopologyByExample.FunctionallyHausdorffSpace (sp16) :=
  propLogic121 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact848 Shared01.fact794
    («conditional_rule.wedge-functionally-hausdorff» (X := (Bool)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : RegularSpace (sp16) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact852 Shared01.fact811
    («conditional_rule.wedge-regular» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : CompletelyRegularSpace (sp16) :=
  propLogic121 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact838 Shared01.fact787
    («conditional_rule.wedge-completely-regular» (X := (Bool)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(NormalSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact803
    («conditional_rule.wedge-normal» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic122 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact782
    («conditional_rule.wedge-completely-normal» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact779
    («conditional_rule.wedge-perfectly-normal» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(PreconnectedSpace (sp16)) :=
  propLogic150 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact846
    («conditional_rule.wedge-connected» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(TopologyByExample.PathPreconnectedSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared00.fact38
    («conditional_rule.wedge-path-connected» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(TopologyByExample.ArcConnectedSpace Bool) :=
  propLogic8 _ _ _ Shared01.fact859 Shared01.fact834 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic150 _ _ _ _ _ Shared00.fact68 Shared01.fact795 fact553
    («conditional_rule.wedge-arc-connected» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : LocallyConnectedSpace (sp16) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared00.fact281 Shared01.fact801
    («conditional_rule.wedge-locally-connected» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact798
    («conditional_rule.wedge-locally-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact799
    («conditional_rule.wedge-locally-arc-connected» (X := (Bool)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  propLogic0 _ _ fact551 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic8 _ _ _ fact555 fact552 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  propLogic124 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared00.fact80
    («conditional_rule.wedge-strongly-connected» (X := (Bool)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : TopologyByExample.TotallyPathDisconnectedSpace (sp16) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact870 Shared01.fact797
    («conditional_rule.wedge-totally-path-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact817
    («conditional_rule.wedge-totally-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact818
    («conditional_rule.wedge-totally-separated» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact821
    («conditional_rule.wedge-zero-dimensional» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact813
    («conditional_rule.wedge-scattered» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : ¬(DiscreteTopology (sp16)) :=
  propLogic122 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact791
    («conditional_rule.wedge-discrete» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact780
    («conditional_rule.wedge-metrizable» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic122 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact781
    («conditional_rule.wedge-completely-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(TopologyByExample.CountablyMetacompactSpace (sp16)) :=
  propLogic122 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact789
    («conditional_rule.wedge-countably-metacompact» (X := (Bool)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(CompactSpace (sp16)) :=
  propLogic122 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact776
    («conditional_rule.wedge-compact» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(ParacompactSpace (sp16)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact795 Shared01.fact805
    («conditional_rule.wedge-paracompact» (X := (Bool)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : T0Space (sp67) :=
  propLogic138 _ _ _ Shared01.fact860 Shared02.fact1077 («conditional_rule.sum-t0» (X := (Bool)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : T1Space (sp67) :=
  propLogic138 _ _ _ Shared01.fact828 Shared02.fact1069 («conditional_rule.sum-t1» (X := (Bool)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : T2Space (sp67) :=
  propLogic138 _ _ _ Shared01.fact827 Shared02.fact1059 («conditional_rule.sum-t2» (X := (Bool)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : T25Space (sp67) :=
  propLogic138 _ _ _ Shared01.fact875 Shared02.fact1095 («conditional_rule.sum-urysohn» (X :=
    (Bool)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : TopologyByExample.FunctionallyHausdorffSpace (sp67) :=
  propLogic138 _ _ _ Shared01.fact848 Shared02.fact1078
    («conditional_rule.sum-functionally-hausdorff» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : RegularSpace (sp67) :=
  propLogic138 _ _ _ Shared01.fact852 Shared02.fact1089 («conditional_rule.sum-regular» (X :=
    (Bool)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : CompletelyRegularSpace (sp67) :=
  propLogic138 _ _ _ Shared01.fact838 Shared02.fact1071 («conditional_rule.sum-completely-regular»
    (X := (Bool)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : NormalSpace (sp67) :=
  propLogic138 _ _ _ Shared00.fact283 Shared02.fact1068 («conditional_rule.sum-normal» (X :=
    (Bool)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(CompletelyNormalSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1064 («conditional_rule.sum-completely-normal» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(PerfectlyNormalSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1065 («conditional_rule.sum-perfectly-normal» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition582 : Nonempty Bool := by
  have h1216 : Nontrivial Bool := inferInstance
  let : Nontrivial Bool := h1216
  have h1215 : Nonempty Bool := (by
    let X := Bool
    let h_nontrivial := h1216
    exact (inferInstance))
  exact h1215

private theorem condition583 : Nonempty TopologyByExample.RudinBernsteinSpace := by
  have h1218 : Nonempty TopologyByExample.RudinBernsteinSpace := inferInstance
  exact h1218

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : ¬(PreconnectedSpace (sp67)) :=
  have _h1217 : Nonempty Bool := condition582
  have _h1219 : Nonempty TopologyByExample.RudinBernsteinSpace := condition583
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  have _h1222 : Nonempty Bool := condition582
  have _h1223 : Nonempty TopologyByExample.RudinBernsteinSpace := condition583
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact585 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : LocallyConnectedSpace (sp67) :=
  propLogic138 _ _ _ Shared00.fact281 Shared02.fact1086 («conditional_rule.sum-locally-connected»
    (X := (Bool)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : ¬(LocallyPathConnectedSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1084 («conditional_rule.sum-locally-path-connected» (X := (Bool))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1085 («conditional_rule.sum-locally-arc-connected» (X := (Bool))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic0 _ _ fact584 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic8 _ _ _ fact587 fact585 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TopologyByExample.StronglyConnectedSpace (sp67)) :=
  have _h1238 : Nonempty Bool := condition582
  have _h1239 : Nonempty TopologyByExample.RudinBernsteinSpace := condition583
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : TopologyByExample.TotallyPathDisconnectedSpace (sp67) :=
  propLogic138 _ _ _ Shared01.fact870 Shared02.fact1083
    («conditional_rule.sum-totally-path-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(TotallyDisconnectedSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1090 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(TotallySeparatedSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1094 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(ZeroDimensionalSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1096 («conditional_rule.sum-zero-dimensional» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1091 («conditional_rule.sum-scattered» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : ¬(DiscreteTopology (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1076 («conditional_rule.sum-discrete» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1066 («conditional_rule.sum-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1067 («conditional_rule.sum-completely-metrizable» (X := (Bool))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : ¬(TopologyByExample.CountablyMetacompactSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1060 («conditional_rule.sum-countably-metacompact» (X := (Bool))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(CompactSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1063 («conditional_rule.sum-compact» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(ParacompactSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact1087 («conditional_rule.sum-paracompact» (X := (Bool)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : T0Space (sp7) :=
  propLogic72 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact118 Shared03.fact314
    («conditional_rule.wedge-t0» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : T1Space (sp7) :=
  propLogic72 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact106 Shared03.fact313
    («conditional_rule.wedge-t1» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(T2Space (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact94
    («conditional_rule.wedge-t2» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : ¬(T25Space (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact121
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact105
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(RegularSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact117
    («conditional_rule.wedge-regular» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact101
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(NormalSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact93
    («conditional_rule.wedge-normal» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(CompletelyNormalSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact97
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact116
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : PreconnectedSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact102 Shared03.fact307
    («conditional_rule.wedge-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(TopologyByExample.PathPreconnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact115
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact89
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(LocallyConnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact112
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : ¬(LocallyPathConnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact114
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact111
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  have _h1296 : Nontrivial TopologyByExample.DispersionCantorChain := condition423
  propLogic69 _ _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact102 Shared03.fact307
    Shared03.fact320 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact620 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : TopologyByExample.StronglyConnectedSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact91 Shared03.fact306
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : TopologyByExample.TotallyPathDisconnectedSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact113 Shared03.fact297
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact119
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact120
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact122
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact103
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : ¬(DiscreteTopology (sp7)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact104
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact95
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact96
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(TopologyByExample.CountablyMetacompactSpace (sp7)) :=
  propLogic71 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact301
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(CompactSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact86
    («conditional_rule.wedge-compact» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(ParacompactSpace (sp7)) :=
  propLogic74 _ _ _ _ _ Shared03.fact108 Shared03.fact319 Shared03.fact324
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : T0Space (sp31) :=
  propLogic138 _ _ _ Shared03.fact144 Shared02.fact665 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : T1Space (sp31) :=
  propLogic138 _ _ _ Shared03.fact133 Shared02.fact664 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : T2Space (sp31) :=
  propLogic138 _ _ _ Shared03.fact130 Shared02.fact663 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : T25Space (sp31) :=
  propLogic138 _ _ _ Shared03.fact147 Shared02.fact677 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : TopologyByExample.FunctionallyHausdorffSpace (sp31) :=
  propLogic138 _ _ _ Shared03.fact140 Shared02.fact666
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.ErdosNormExtension)) (Y
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : RegularSpace (sp31) :=
  propLogic138 _ _ _ Shared03.fact141 Shared02.fact670 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : CompletelyRegularSpace (sp31) :=
  propLogic138 _ _ _ Shared03.fact135 Shared02.fact658 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.ErdosNormExtension)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(NormalSpace (sp31)) :=
  propLogic97 _ _ _ Shared02.fact655 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic97 _ _ _ Shared02.fact656 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic97 _ _ _ Shared02.fact669 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition644 : Nonempty TopologyByExample.ErdosNormExtension := by
  have h1345 : Nonempty TopologyByExample.ErdosNormExtension := inferInstance
  exact h1345

private theorem condition645 : Nonempty TopologyByExample.NaturalsContinuumPower := by
  have h1347 : Nonempty TopologyByExample.NaturalsContinuumPower := inferInstance
  exact h1347

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(PreconnectedSpace (sp31)) :=
  have _h1346 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h1348 : Nonempty TopologyByExample.NaturalsContinuumPower := condition645
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(TopologyByExample.PathPreconnectedSpace (sp31)) :=
  have _h1351 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h1352 : Nonempty TopologyByExample.NaturalsContinuumPower := condition645
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic0 _ _ fact647 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : TopologicalSpace.SeparableSpace TopologyByExample.ErdosNormExtension :=
  propLogic4 _ _ Shared03.fact142 (fun _ ↦ «conditional_rule.second-countable-implies-separable» (X
    := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ∀ S : Set (Set TopologyByExample.ErdosNormExtension), (∀ s ∈ S, IsOpen s
    ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
  propLogic3 _ _ fact649 (fun _ ↦ «conditional_rule.separable-implies-countable-chain-condition» (X
    := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(DiscreteTopology TopologyByExample.ErdosNormExtension) :=
  propLogic27 _ _ _ fact650 Shared03.fact136 (fun h1 _ ↦
    «conditional_rule.countable-chain-condition-discrete-implies-countable» (X :=
    (TopologyByExample.ErdosNormExtension)) (h1 := h1))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : ¬(LocallyConnectedSpace TopologyByExample.ErdosNormExtension) :=
  propLogic39 _ _ _ Shared03.fact132 fact651 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : ¬(LocallyConnectedSpace (sp31)) :=
  propLogic100 _ _ _ fact652 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : ¬(LocallyPathConnectedSpace TopologyByExample.ErdosNormExtension) :=
  propLogic7 _ _ _ Shared03.fact145 fact651 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic100 _ _ _ fact654 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ErdosNormExtension) :=
  propLogic0 _ _ fact654 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic100 _ _ _ fact656 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic0 _ _ fact646 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic1 _ _ fact658 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(TopologyByExample.StronglyConnectedSpace (sp31)) :=
  have _h1379 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h1380 : Nonempty TopologyByExample.NaturalsContinuumPower := condition645
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : TopologyByExample.TotallyPathDisconnectedSpace (sp31) :=
  propLogic138 _ _ _ Shared03.fact145 Shared02.fact676
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : TotallyDisconnectedSpace (sp31) :=
  propLogic138 _ _ _ Shared03.fact132 Shared02.fact675 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.ErdosNormExtension)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic100 _ _ _ Shared03.fact146 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic100 _ _ _ Shared03.fact148 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic100 _ _ _ Shared03.fact143 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(DiscreteTopology (sp31)) :=
  propLogic100 _ _ _ fact651 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic97 _ _ _ Shared02.fact652 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic97 _ _ _ Shared02.fact653 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(TopologyByExample.CountablyMetacompactSpace (sp31)) :=
  propLogic97 _ _ _ Shared02.fact659 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

private theorem fact670 : ¬(SigmaCompactSpace TopologyByExample.ErdosNormExtension) :=
  propLogic224 _ _ _ _ _ Shared03.fact131 Shared03.fact130 Shared03.fact132 Shared03.fact148 (fun _
    _ _ _ ↦
    «conditional_rule.normal-hausdorff-sigma-compact-totally-disconnected-implies-zero-dimensional»
    (X := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(CompactSpace TopologyByExample.ErdosNormExtension) :=
  propLogic0 _ _ fact670 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : ¬(CompactSpace (sp31)) :=
  propLogic100 _ _ _ fact671 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : ¬(ParacompactSpace (sp31)) :=
  propLogic97 _ _ _ Shared02.fact668 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : T0Space (sp38) :=
  propLogic138 _ _ _ Shared03.fact144 Shared02.fact1115 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : T1Space (sp38) :=
  propLogic138 _ _ _ Shared03.fact133 Shared02.fact1105 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : T2Space (sp38) :=
  propLogic138 _ _ _ Shared03.fact130 Shared02.fact1097 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : T25Space (sp38) :=
  propLogic138 _ _ _ Shared03.fact147 Shared02.fact1131 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : TopologyByExample.FunctionallyHausdorffSpace (sp38) :=
  propLogic138 _ _ _ Shared03.fact140 Shared02.fact1116
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.ErdosNormExtension)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : RegularSpace (sp38) :=
  propLogic138 _ _ _ Shared03.fact141 Shared02.fact1124 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : CompletelyRegularSpace (sp38) :=
  propLogic138 _ _ _ Shared03.fact135 Shared02.fact1107 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : NormalSpace (sp38) :=
  propLogic138 _ _ _ Shared03.fact131 Shared02.fact1104 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(CompletelyNormalSpace (sp38)) :=
  propLogic97 _ _ _ Shared02.fact1100 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic97 _ _ _ Shared02.fact1101 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

private theorem condition684 : Nonempty TopologyByExample.RudinDowker.Space := by
  have h1430 : Nonempty TopologyByExample.RudinDowker.Space := inferInstance
  exact h1430

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(PreconnectedSpace (sp38)) :=
  have _h1429 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h1431 : Nonempty TopologyByExample.RudinDowker.Space := condition684
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  have _h1434 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h1435 : Nonempty TopologyByExample.RudinDowker.Space := condition684
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact686 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(LocallyConnectedSpace (sp38)) :=
  propLogic100 _ _ _ fact652 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic100 _ _ _ fact654 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic100 _ _ _ fact656 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic0 _ _ fact685 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact691 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  have _h1450 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h1451 : Nonempty TopologyByExample.RudinDowker.Space := condition684
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : TopologyByExample.TotallyPathDisconnectedSpace (sp38) :=
  propLogic138 _ _ _ Shared03.fact145 Shared02.fact1121
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : TotallyDisconnectedSpace (sp38) :=
  propLogic138 _ _ _ Shared03.fact132 Shared02.fact1130
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.ErdosNormExtension)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic100 _ _ _ Shared03.fact146 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic100 _ _ _ Shared03.fact148 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic100 _ _ _ Shared03.fact143 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(DiscreteTopology (sp38)) :=
  propLogic100 _ _ _ fact651 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic97 _ _ _ Shared02.fact1102 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic97 _ _ _ Shared02.fact1103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(TopologyByExample.CountablyMetacompactSpace (sp38)) :=
  propLogic97 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(CompactSpace (sp38)) :=
  propLogic100 _ _ _ fact671 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(ParacompactSpace (sp38)) :=
  propLogic97 _ _ _ Shared02.fact1127 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.RudinDowker.Space)))

private theorem fact705 : TopologyByExample.HasClosedPoint
    TopologyByExample.DispersionTailSolomonScattered :=
    TopologyByExample.DispersionTailSolomonScattered.hasClosedPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : T0Space (sp12) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 fact705 Shared03.fact533 fact67
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(T1Space (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact76 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(T2Space (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact78 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(T25Space (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact80 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact705 fact82
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(RegularSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact85 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact705 fact88
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : ¬(NormalSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact91 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(CompletelyNormalSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact705 fact93
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact97 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : PreconnectedSpace (sp12) :=
  propLogic109 _ _ _ _ _ Shared03.fact539 fact705 Shared03.fact524 fact70
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(TopologyByExample.PathPreconnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact73 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact705 fact74 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(LocallyConnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact102
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact104
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic0 _ _ fact104 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact721
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

private theorem condition723 : Nontrivial TopologyByExample.DispersionTailSolomonScattered := by
  have h1510 : Nontrivial TopologyByExample.DispersionTailSolomonScattered := inferInstance
  exact h1510

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  have _h1511 : Nontrivial TopologyByExample.DispersionTailSolomonScattered := condition723
  propLogic110 _ _ _ _ _ _ Shared03.fact539 fact705 Shared03.fact524 fact70 Shared03.fact540
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact724 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : TopologyByExample.StronglyConnectedSpace (sp12) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 fact705 Shared03.fact526 fact69
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact76 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact727
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(DiscreteTopology TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic0 _ _ fact102 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(TotallyDisconnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic9 _ _ _ fact70 fact729 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact730
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : ¬(TotallySeparatedSpace
    TopologyByExample.DispersionTailSolomonScattered) :=
  propLogic1 _ _ fact730 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact732
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(ZeroDimensionalSpace TopologyByExample.DispersionTailSolomonScattered)
    :=
  propLogic9 _ _ _ fact70 fact87 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact734
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : TopologyByExample.ScatteredSpace (sp12) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 fact705 Shared03.fact516 fact66
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(DiscreteTopology (sp12)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact705 fact729 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact116 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact705 fact119
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(TopologyByExample.CountablyMetacompactSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact705 fact95
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : ¬(CompactSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact705 fact123 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : ¬(ParacompactSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact705 fact125 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : TopologyByExample.BiconnectedSpace
    TopologyByExample.DispersionTailSolomonScattered :=
  propLogic3 _ _ fact71 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.DispersionTailSolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : TopologyByExample.ScatteredSpace
    TopologyByExample.ScatteredDoubleSolomon.Space := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : T0Space TopologyByExample.ScatteredDoubleSolomon.Space :=
  propLogic4 _ _ fact744 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : T0Space (sp39) :=
  propLogic138 _ _ _ Shared03.fact998 fact745 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : T2Space TopologyByExample.ScatteredDoubleSolomon.Space := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : T1Space TopologyByExample.ScatteredDoubleSolomon.Space :=
  propLogic3 _ _ fact747 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : T1Space (sp39) :=
  propLogic138 _ _ _ Shared03.fact993 fact748 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : T2Space (sp39) :=
  propLogic138 _ _ _ Shared03.fact954 fact747 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : CompletelyRegularSpace TopologyByExample.ScatteredDoubleSolomon.Space :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : RegularSpace TopologyByExample.ScatteredDoubleSolomon.Space :=
  propLogic4 _ _ fact751 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : T25Space TopologyByExample.ScatteredDoubleSolomon.Space :=
  propLogic36 _ _ _ fact745 fact752 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : T25Space (sp39) :=
  propLogic138 _ _ _ Shared03.fact1002 fact753 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ScatteredDoubleSolomon.Space :=
  propLogic6 _ _ _ fact751 fact745 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : TopologyByExample.FunctionallyHausdorffSpace (sp39) :=
  propLogic138 _ _ _ Shared03.fact978 fact755 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : RegularSpace (sp39) :=
  propLogic138 _ _ _ Shared03.fact991 fact752 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact973 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(NormalSpace TopologyByExample.ScatteredDoubleSolomon.Space) :=
    TopologyByExample.ScatteredDoubleSolomon.not_normalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(NormalSpace (sp39)) :=
  propLogic97 _ _ _ fact759 («conditional_rule.sum-normal» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(CompletelyNormalSpace TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic0 _ _ fact759 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic97 _ _ _ fact761 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(PerfectlyNormalSpace TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic1 _ _ fact761 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic97 _ _ _ fact763 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition765 : Nonempty TopologyByExample.Mysior := by
  have h1586 : Nonempty TopologyByExample.Mysior := ⟨TopologyByExample.Mysior.infty⟩
  exact h1586

private theorem condition766 : Nonempty TopologyByExample.ScatteredDoubleSolomon.Space := by
  have h1588 : Nonempty TopologyByExample.ScatteredDoubleSolomon.Space := inferInstance
  exact h1588

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(PreconnectedSpace (sp39)) :=
  have _h1587 : Nonempty TopologyByExample.Mysior := condition765
  have _h1589 : Nonempty TopologyByExample.ScatteredDoubleSolomon.Space := condition766
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  have _h1592 : Nonempty TopologyByExample.Mysior := condition765
  have _h1593 : Nonempty TopologyByExample.ScatteredDoubleSolomon.Space := condition766
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact768 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : TotallyDisconnectedSpace TopologyByExample.ScatteredDoubleSolomon.Space :=
  propLogic41 _ _ _ fact744 fact748 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(TotallySeparatedSpace TopologyByExample.ScatteredDoubleSolomon.Space)
    := TopologyByExample.ScatteredDoubleSolomon.not_totallySeparatedSpace

private theorem fact772 : ¬(ExtremallyDisconnected TopologyByExample.ScatteredDoubleSolomon.Space)
    :=
  propLogic8 _ _ _ fact747 fact771 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-t2-implies-totally-separated» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : ¬(DiscreteTopology TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic0 _ _ fact772 (fun _ ↦ «conditional_rule.discrete-implies-extremally-disconnected» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : ¬(LocallyConnectedSpace TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic39 _ _ _ fact770 fact773 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : ¬(LocallyConnectedSpace (sp39)) :=
  propLogic97 _ _ _ fact774 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : ¬(LocallyPathConnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic1 _ _ fact774 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic97 _ _ _ fact776 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic39 _ _ _ fact744 fact773 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic97 _ _ _ fact778 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic0 _ _ fact767 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact780 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  have _h1620 : Nonempty TopologyByExample.Mysior := condition765
  have _h1621 : Nonempty TopologyByExample.ScatteredDoubleSolomon.Space := condition766
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space :=
  propLogic4 _ _ fact770 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : TopologyByExample.TotallyPathDisconnectedSpace (sp39) :=
  propLogic138 _ _ _ Shared03.fact952 fact783 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : TotallyDisconnectedSpace (sp39) :=
  propLogic138 _ _ _ Shared03.fact951 fact770 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic97 _ _ _ fact771 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : ¬(ZeroDimensionalSpace TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic48 _ _ _ fact745 fact771 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic97 _ _ _ fact787 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : TopologyByExample.ScatteredSpace (sp39) :=
  propLogic138 _ _ _ Shared00.fact700 fact744 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(DiscreteTopology (sp39)) :=
  propLogic97 _ _ _ fact773 («conditional_rule.sum-discrete» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : ¬(ParacompactSpace TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic39 _ _ _ fact747 fact759 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic0 _ _ fact791 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic97 _ _ _ fact792 («conditional_rule.sum-metrizable» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic0 _ _ fact792 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic97 _ _ _ fact794 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) :=
    TopologyByExample.ScatteredDoubleSolomon.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(TopologyByExample.CountablyMetacompactSpace (sp39)) :=
  propLogic97 _ _ _ fact796 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(CompactSpace TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic38 _ _ _ fact747 fact759 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(CompactSpace (sp39)) :=
  propLogic97 _ _ _ fact798 («conditional_rule.sum-compact» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : ¬(ParacompactSpace (sp39)) :=
  propLogic97 _ _ _ fact791 («conditional_rule.sum-paracompact» (X := (TopologyByExample.Mysior))
    (Y := (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(PreconnectedSpace TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic38 _ _ _ fact770 fact773 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic1 _ _ fact801 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

private theorem fact803 : ¬(Subsingleton TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic1 _ _ fact773 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic8 _ _ _ fact744 fact803 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic0 _ _ fact801 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic1 _ _ fact805 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(IndiscreteTopology TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic1 _ _ fact798 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) :=
  propLogic48 _ _ _ fact751 fact807 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.ScatteredDoubleSolomon.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : TopologyByExample.ScatteredSpace TopologyByExample.DispersionTailNat :=
    TopologyByExample.DispersionTailNat.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : T0Space TopologyByExample.DispersionTailNat :=
  propLogic4 _ _ fact809 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : T0Space (sp54) :=
  propLogic105 _ _ fact810 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : TopologyByExample.HasDispersionPoint TopologyByExample.DispersionTailNat
    := TopologyByExample.DispersionTailNat.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : TopologyByExample.BiconnectedSpace TopologyByExample.DispersionTailNat :=
  propLogic3 _ _ fact812 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : PreconnectedSpace TopologyByExample.DispersionTailNat :=
  propLogic4 _ _ fact813 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : TopologyByExample.HasIsolatedPoint TopologyByExample.DispersionTailNat :=
  propLogic221 _ _ _ fact809 fact812 (fun _ h2 ↦
    «conditional_rule.scattered-no-isolated-implies-not-dispersion-point» (X :=
    (TopologyByExample.DispersionTailNat)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DispersionTailNat) :=
    TopologyByExample.DispersionTailNat.not_pathPreconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DispersionTailNat) :=
  propLogic0 _ _ fact816 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

private theorem fact818 : ¬(Subsingleton TopologyByExample.DispersionTailNat) :=
  propLogic1 _ _ fact817 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : ¬(T1Space TopologyByExample.DispersionTailNat) :=
  propLogic106 _ _ _ _ fact814 fact815 fact818 (fun _ _ _ ↦
    «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : ¬(T1Space (sp54)) :=
  propLogic107 _ _ fact819 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : ¬(T2Space TopologyByExample.DispersionTailNat) :=
  propLogic1 _ _ fact819 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : ¬(T2Space (sp54)) :=
  propLogic32 _ _ fact821 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(T25Space TopologyByExample.DispersionTailNat) :=
  propLogic1 _ _ fact821 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : ¬(T25Space (sp54)) :=
  propLogic107 _ _ fact823 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DispersionTailNat :=
  propLogic41 _ _ _ fact813 fact809 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.DispersionTailNat) :=
  propLogic12 _ _ _ fact825 fact818 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic107 _ _ fact826 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(R0Space TopologyByExample.DispersionTailNat) :=
  propLogic8 _ _ _ fact810 fact819 (fun _ _ ↦ «conditional_rule.r0-t0-implies-t1» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(RegularSpace TopologyByExample.DispersionTailNat) :=
  propLogic1 _ _ fact828 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(RegularSpace (sp54)) :=
  propLogic32 _ _ fact829 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(IndiscreteTopology TopologyByExample.DispersionTailNat) :=
  propLogic0 _ _ fact816 (fun _ ↦ «conditional_rule.indiscrete-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : ¬(CompletelyRegularSpace TopologyByExample.DispersionTailNat) :=
  propLogic2 _ _ _ fact825 fact831 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(CompletelyRegularSpace (sp54)) :=
  propLogic107 _ _ fact832 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.DispersionTailNat)))

private theorem fact834 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.DispersionTailNat) :=
  propLogic1 _ _ fact816 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(NormalSpace TopologyByExample.DispersionTailNat) :=
  propLogic8 _ _ _ fact825 fact834 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(NormalSpace (sp54)) :=
  propLogic32 _ _ fact835 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(CompletelyNormalSpace TopologyByExample.DispersionTailNat) :=
  propLogic0 _ _ fact835 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : ¬(CompletelyNormalSpace (sp54)) :=
  propLogic32 _ _ fact837 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(PerfectlyNormalSpace TopologyByExample.DispersionTailNat) :=
  propLogic1 _ _ fact837 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic13 _ _ fact839 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : TopologyByExample.PathPreconnectedSpace (sp54) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : PreconnectedSpace (sp54) :=
  propLogic3 _ _ fact841 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : TopologyByExample.ArcConnectedSpace (sp54) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(LocallyConnectedSpace TopologyByExample.DispersionTailNat) :=
  propLogic11 _ _ _ fact812 fact816 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : ¬(LocallyConnectedSpace (sp54)) :=
  propLogic32 _ _ fact844 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : ¬(LocallyPathConnectedSpace TopologyByExample.DispersionTailNat) :=
  propLogic1 _ _ fact844 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(LocallyPathConnectedSpace (sp54)) :=
  propLogic32 _ _ fact846 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact847 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp54)))

private theorem condition849 : Nonempty TopologyByExample.DispersionTailNat := by
  have h1748 : Nonempty TopologyByExample.DispersionTailNat := inferInstance
  exact h1748

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  have _h1749 : Nonempty TopologyByExample.DispersionTailNat := condition849
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic1 _ _ fact850 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  have _h1754 : Nonempty TopologyByExample.DispersionTailNat := condition849
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic1 _ _ fact820 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic1 _ _ fact820 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic1 _ _ fact822 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(ZeroDimensionalSpace (sp54)) :=
  have _h1763 : Nonempty TopologyByExample.DispersionTailNat := condition849
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  have _h1766 : Nonempty TopologyByExample.DispersionTailNat := condition849
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(ParacompactSpace TopologyByExample.DispersionTailNat) :=
    TopologyByExample.DispersionTailNat.not_paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.DispersionTailNat) :=
  propLogic0 _ _ fact858 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic32 _ _ fact859 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(DiscreteTopology (sp54)) :=
  propLogic0 _ _ fact860 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DispersionTailNat) :=
  propLogic0 _ _ fact859 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic32 _ _ fact862 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DispersionTailNat :=
    TopologyByExample.DispersionTailNat.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic105 _ _ fact864 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(CompactSpace TopologyByExample.DispersionTailNat) :=
  propLogic0 _ _ fact858 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(CompactSpace (sp54)) :=
  propLogic32 _ _ fact866 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(ParacompactSpace (sp54)) :=
  propLogic13 _ _ fact858 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(T0Space (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared03.fact1228
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(T1Space (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool
    ⊤)))) :=
  propLogic1 _ _ Shared03.fact838 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) :=
  propLogic149 _ _ _ _ _ Shared03.fact833 Shared03.fact413 fact870 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : ¬(T1Space (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact871 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(TopologyByExample.SoberSpace (ℕ → (ℝ × WithTopology Bool ⊤))) :=
  propLogic0 _ _ Shared03.fact837 (fun _ ↦ «conditional_rule.sober-implies-t0» (X := (ℕ → (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(TopologyByExample.SoberSpace (TopologyByExample.OpenExtension (ℕ → (ℝ
    × WithTopology Bool ⊤)))) :=
  propLogic23 _ _ fact873 («conditional_rule.open-extension-sober» (X := (ℕ → (ℝ × WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : ¬(T2Space (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool
    ⊤)))) :=
  propLogic1 _ _ fact874 (fun _ ↦ «conditional_rule.t2-implies-sober» (X :=
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) :=
  propLogic149 _ _ _ _ _ Shared03.fact833 Shared03.fact413 fact875 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(T2Space (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact876 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(T25Space (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool
    ⊤)))) :=
  propLogic1 _ _ fact875 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) :=
  propLogic149 _ _ _ _ _ Shared03.fact833 Shared03.fact413 fact878
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(T25Space (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact879
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact881 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (ℕ → (ℝ × WithTopology
    Bool ⊤))))

private theorem fact882 : PreconnectedSpace (ℕ → (ℝ × WithTopology Bool ⊤)) :=
  propLogic26 _ _ Shared01.fact184 («conditional_rule.countable-power-connected» (X := (ℝ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : TopologyByExample.PathPreconnectedSpace (ℕ → (ℝ × WithTopology Bool ⊤)) :=
  propLogic26 _ _ Shared01.fact223 («conditional_rule.countable-power-path-connected» (X := (ℝ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : ¬(TopologyByExample.StronglyConnectedSpace (ℕ → (ℝ × WithTopology Bool
    ⊤))) :=
  propLogic23 _ _ Shared01.fact226 («conditional_rule.countable-power-strongly-connected» (X := (ℝ
    × WithTopology Bool ⊤)))

private theorem fact885 : ¬(TopologyByExample.BiconnectedSpace (ℕ → (ℝ × WithTopology Bool ⊤))) :=
  propLogic8 _ _ _ fact883 fact884 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (ℕ → (ℝ ×
    WithTopology Bool ⊤))))

private theorem fact886 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension (ℕ
    → (ℝ × WithTopology Bool ⊤)))) :=
  propLogic223 _ _ _ fact882 fact885 («conditional_rule.open-extension-biconnected-reflection» (X
    := (ℕ → (ℝ × WithTopology Bool ⊤))))

private theorem fact887 : ¬(Subsingleton (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤)))) :=
  propLogic1 _ _ fact886 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))))

private theorem fact888 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))) :=
  propLogic12 _ _ _ fact881 fact887 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))))

private theorem fact889 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))) :=
  propLogic111 _ _ _ _ _ Shared03.fact833 Shared03.fact413 fact888
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ
    × WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact889
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact891 : WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension (ℕ → (ℝ ×
    WithTopology Bool ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X := (ℕ → (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : ¬(WeaklyLocallyCompactSpace (ℕ → (ℝ × WithTopology Bool ⊤))) :=
  propLogic225 _ _ Shared01.fact172 («conditional_rule.countable-power-weakly-locally-compact» (X
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : ¬(LocallyCompactSpace (ℕ → (ℝ × WithTopology Bool ⊤))) :=
  propLogic0 _ _ fact892 (fun _ ↦ «conditional_rule.locally-compact-implies-weakly-locally-compact»
    (X := (ℕ → (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : ¬(LocallyCompactSpace (TopologyByExample.OpenExtension (ℕ → (ℝ ×
    WithTopology Bool ⊤)))) :=
  propLogic23 _ _ fact893 («conditional_rule.open-extension-locally-compact» (X := (ℕ → (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : ¬(RegularSpace (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤)))) :=
  propLogic39 _ _ _ fact891 fact894 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-locally-compact» (X :=
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : ¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) :=
  propLogic149 _ _ _ _ _ Shared03.fact833 Shared03.fact413 fact895
    («conditional_rule.wedge-regular» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : ¬(RegularSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact896
    («conditional_rule.wedge-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (ℕ → (ℝ ×
    WithTopology Bool ⊤)))) :=
  propLogic0 _ _ fact895 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) :=
  propLogic111 _ _ _ _ _ Shared03.fact833 Shared03.fact413 fact898
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ ×
    WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact899
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : NormalSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared03.fact1226 Shared03.fact392
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : CompletelyNormalSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared03.fact1223 Shared03.fact375
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) :=
  propLogic112 _ _ _ _ _ Shared03.fact833 Shared03.fact413 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ ×
    WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact903
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : PreconnectedSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared03.fact1224 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared03.fact1227 Shared03.fact397
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : TopologyByExample.ArcConnectedSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared03.fact1222 Shared03.fact396
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : ¬(LocallyConnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared00.fact1056
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared00.fact1060
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  propLogic8 _ _ _ fact906 fact911 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp3)))

private theorem fact913 : ¬(TopologyByExample.UltraconnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared00.fact1065
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic141 _ _ _ _ fact906 fact909 fact913 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp3)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared01.fact707
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared01.fact720
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared00.fact1064
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared00.fact1067
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared00.fact1059
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : ¬(DiscreteTopology (sp3)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 Shared01.fact719
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact921 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) :=
  propLogic112 _ _ _ _ _ Shared03.fact833 Shared03.fact413 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ ×
    WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact921
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))) :=
  propLogic173 _ _ _ _ _ Shared03.fact833 Shared03.fact413 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ
    × WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact923
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact925 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (ℕ → (ℝ ×
    WithTopology Bool ⊤))))

private theorem fact926 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) :=
  propLogic3 _ _ fact925 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))))

private theorem fact927 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) :=
  propLogic109 _ _ _ _ _ Shared03.fact833 Shared03.fact413 fact926 Shared03.fact449
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ
    × WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : TopologyByExample.CountablyMetacompactSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact927 Shared03.fact387
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact929 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) :=
  propLogic173 _ _ _ _ _ Shared03.fact833 Shared03.fact413 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(CompactSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact929
    («conditional_rule.wedge-compact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact931 : ¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) :=
  propLogic112 _ _ _ _ _ Shared03.fact833 Shared03.fact413 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpenExtension (ℕ → (ℝ ×
    WithTopology Bool ⊤)))) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(ParacompactSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1225 Shared03.fact373 fact931
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : T1Space (sp60) :=
    TopologyByExample.UltrafilterTopology.t1Space_hyperfilter

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : T0Space (sp60) :=
  propLogic3 _ _ fact933 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp60)))

private theorem fact935 : T0Space (TopologyByExample.UniformCone (sp60)) :=
  propLogic105 _ _ fact934 («conditional_rule.uniform-cone-t0» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : T0Space (sp8) :=
  propLogic105 _ _ fact935 («conditional_rule.uniform-cone-t0» (X := (TopologyByExample.UniformCone
    (sp60))))

private theorem fact937 : T1Space (TopologyByExample.UniformCone (sp60)) :=
  propLogic105 _ _ fact933 («conditional_rule.uniform-cone-t1» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : T1Space (sp8) :=
  propLogic105 _ _ fact937 («conditional_rule.uniform-cone-t1» (X := (TopologyByExample.UniformCone
    (sp60))))

private theorem fact939 : ¬(TopologyByExample.SoberSpace (sp60)) :=
    TopologyByExample.DomainTheorySeedValues.freeUltrafilterTopology_not_soberSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : ¬(T2Space (sp60)) :=
  propLogic1 _ _ fact939 (fun _ ↦ «conditional_rule.t2-implies-sober» (X := (sp60)))

private theorem fact941 : ¬(T2Space (TopologyByExample.UniformCone (sp60))) :=
  propLogic32 _ _ fact940 («conditional_rule.uniform-cone-t2-reflection» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : ¬(T2Space (sp8)) :=
  propLogic32 _ _ fact941 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : ¬(T25Space (sp60)) :=
  propLogic1 _ _ fact940 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp60)))

private theorem fact944 : ¬(T25Space (TopologyByExample.UniformCone (sp60))) :=
  propLogic107 _ _ fact943 («conditional_rule.uniform-cone-urysohn» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : ¬(T25Space (sp8)) :=
  propLogic107 _ _ fact944 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  propLogic0 _ _ fact943 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp60)))

private theorem fact947 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (sp60))) :=
  propLogic107 _ _ fact946 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  propLogic107 _ _ fact947 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(RegularSpace (sp60)) :=
  propLogic12 _ _ _ fact934 fact943 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (sp60)))

private theorem fact950 : ¬(RegularSpace (TopologyByExample.UniformCone (sp60))) :=
  propLogic32 _ _ fact949 («conditional_rule.uniform-cone-regular-reflection» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : ¬(RegularSpace (sp8)) :=
  propLogic32 _ _ fact950 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : PreirreducibleSpace (sp60) :=
    TopologyByExample.UltrafilterTopology.preirreducibleSpace_hyperfilter

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : TopologyByExample.StronglyConnectedSpace (sp60) :=
  propLogic4 _ _ fact952 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(WeaklyLocallyCompactSpace (sp60)) :=
    TopologyByExample.UltrafilterTopology.not_weaklyLocallyCompactSpace_hyperfilter

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(CompactSpace (sp60)) :=
  propLogic0 _ _ fact954 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (sp60)))

private theorem fact956 : ¬(IndiscreteTopology (sp60)) :=
  propLogic1 _ _ fact955 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ¬(CompletelyRegularSpace (sp60)) :=
  propLogic2 _ _ _ fact953 fact956 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X := (sp60)))

private theorem fact958 : ¬(CompletelyRegularSpace (TopologyByExample.UniformCone (sp60))) :=
  propLogic107 _ _ fact957 («conditional_rule.uniform-cone-completely-regular» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(CompletelyRegularSpace (sp8)) :=
  propLogic107 _ _ fact958 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : Countable (sp60) := inferInstance

private theorem fact961 : TopologyByExample.MetacompactSpace (sp60) :=
  propLogic6 _ _ _ fact960 fact933 (fun _ _ ↦ «conditional_rule.countable-t1-implies-metacompact»
    (X := (sp60)))

private theorem fact962 : ¬(TopologyByExample.UltraconnectedSpace (sp60)) :=
  propLogic10 _ _ _ fact961 fact955 (fun _ _ ↦
    «conditional_rule.ultraconnected-metacompact-implies-compact» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : ¬(NormalSpace (sp60)) :=
  propLogic8 _ _ _ fact953 fact962 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(NormalSpace (TopologyByExample.UniformCone (sp60))) :=
  propLogic32 _ _ fact963 («conditional_rule.uniform-cone-normal-reflection» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(NormalSpace (sp8)) :=
  propLogic32 _ _ fact964 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(CompletelyNormalSpace (sp60)) :=
  propLogic0 _ _ fact963 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X := (sp60)))

private theorem fact967 : ¬(CompletelyNormalSpace (TopologyByExample.UniformCone (sp60))) :=
  propLogic32 _ _ fact966 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : ¬(CompletelyNormalSpace (sp8)) :=
  propLogic32 _ _ fact967 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : LindelofSpace (sp60) :=
  propLogic4 _ _ fact960 (fun _ ↦ «conditional_rule.countable-implies-lindelof» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(CountablyCompactSpace (sp60)) :=
  propLogic7 _ _ _ fact969 fact955 (fun _ _ ↦
    «conditional_rule.lindelof-countably-compact-implies-compact» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : ¬(TopologyByExample.CountablyParacompactSpace (sp60)) :=
  propLogic39 _ _ _ fact952 fact970 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : ¬(PerfectlyNormalSpace (sp60)) :=
  propLogic1 _ _ fact971 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (sp60))) :=
  propLogic13 _ _ fact972 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic13 _ _ fact973 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : TopologyByExample.PathPreconnectedSpace (sp8) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : PreconnectedSpace (sp8) :=
  propLogic3 _ _ fact975 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : TopologyByExample.ArcConnectedSpace (sp8) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : LocallyConnectedSpace (sp60) :=
  propLogic4 _ _ fact952 (fun _ ↦ «conditional_rule.open-sets-meet-locally-connected» (X := (sp60)))

private theorem fact979 : LocallyConnectedSpace (TopologyByExample.UniformCone (sp60)) :=
  propLogic4 _ _ fact978 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : LocallyConnectedSpace (sp8) :=
  propLogic4 _ _ fact979 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : TopologyByExample.TotallyPathDisconnectedSpace (sp60) :=
  propLogic41 _ _ _ fact960 fact933 (fun _ _ ↦
    «conditional_rule.countable-t1-implies-totally-path-disconnected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(DiscreteTopology (sp60)) :=
  propLogic0 _ _ fact954 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(LocallyPathConnectedSpace (sp60)) :=
  propLogic7 _ _ _ fact981 fact982 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (sp60)))

private theorem fact984 : ¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone (sp60))) :=
  propLogic32 _ _ fact983 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic32 _ _ fact984 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic0 _ _ fact985 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp8)))

private theorem condition987 : Nonempty (TopologyByExample.UniformCone (sp60)) := by
  have h2013 : Nonempty (TopologyByExample.UniformCone (sp60)) := inferInstance
  exact h2013

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  have _h2014 : Nonempty (TopologyByExample.UniformCone (sp60)) := condition987
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact988 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  have _h2019 : Nonempty (TopologyByExample.UniformCone (sp60)) := condition987
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(Subsingleton (sp8)) :=
  propLogic1 _ _ fact988 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic48 _ _ _ fact975 fact991 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  propLogic0 _ _ fact940 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp60)))

private theorem fact994 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (sp60))) :=
  propLogic32 _ _ fact993 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic32 _ _ fact994 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(DiscreteTopology (sp8)) :=
  propLogic0 _ _ fact995 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic9 _ _ _ fact976 fact996 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic1 _ _ fact942 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : ¬(ZeroDimensionalSpace (sp8)) :=
  have _h2038 : Nonempty (TopologyByExample.UniformCone (sp60)) := condition987
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  have _h2041 : Nonempty (TopologyByExample.UniformCone (sp60)) := condition987
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (TopologyByExample.UniformCone
    (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  propLogic197 _ _ _ _ fact978 fact981 fact982 (fun _ _ _ ↦
    «conditional_rule.discrete-of-locally-connected-completely-metrizable-totally-path-disconnected»
    (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (sp60))) :=
  propLogic32 _ _ fact1001 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic32 _ _ fact1002 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic3 _ _ fact961 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (sp60)) :=
  propLogic105 _ _ fact1004 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : TopologyByExample.CountablyMetacompactSpace (sp8) :=
  propLogic105 _ _ fact1005 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.UniformCone (sp60))))

private theorem fact1007 : ¬(CompactSpace (TopologyByExample.UniformCone (sp60))) :=
  propLogic32 _ _ fact955 («conditional_rule.uniform-cone-compact-reflection» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(CompactSpace (sp8)) :=
  propLogic32 _ _ fact1007 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(ParacompactSpace (sp60)) :=
  propLogic1 _ _ fact971 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp60)))

private theorem fact1010 : ¬(ParacompactSpace (TopologyByExample.UniformCone (sp60))) :=
  propLogic13 _ _ fact1009 («conditional_rule.uniform-cone-paracompact» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(ParacompactSpace (sp8)) :=
  propLogic13 _ _ fact1010 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.UniformCone (sp60))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1013 : Nonempty unitInterval := by
  have h2068 : Nonempty unitInterval := inferInstance
  exact h2068

private theorem condition1014 : Nonempty ℝ := by
  have h2072 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h2072

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1015 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h2073 : Nonempty ℝ := condition1014
  let : Nonempty ℝ := h2073
  have h2074 : Nonempty (WithTopology Bool ⊤) := condition439
  let : Nonempty (WithTopology Bool ⊤) := h2074
  have h2071 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h2071

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1016 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)) := by
  have h2075 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  let : Nonempty (ℝ × WithTopology Bool ⊤) := h2075
  have h2070 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := inferInstance
  exact h2070

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(T0Space (sp43)) :=
  have _h2069 : Nonempty unitInterval := condition1013
  have _h2076 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1012 («conditional_rule.product-t0» (X := (unitInterval)) (Y := ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : ¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : ¬(T1Space (sp43)) :=
  have _h2081 : Nonempty unitInterval := condition1013
  have _h2082 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1018 («conditional_rule.product-t1» (X := (unitInterval)) (Y := ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : ¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(T2Space (sp43)) :=
  have _h2087 : Nonempty unitInterval := condition1013
  have _h2088 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1020 («conditional_rule.product-t2» (X := (unitInterval)) (Y := ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : ¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : ¬(T25Space (sp43)) :=
  have _h2093 : Nonempty unitInterval := condition1013
  have _h2094 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1022 («conditional_rule.product-urysohn» (X := (unitInterval)) (Y := ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact1024 : ¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  have _h2099 : Nonempty unitInterval := condition1013
  have _h2100 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1024 («conditional_rule.product-functionally-hausdorff» (X :=
    (unitInterval)) (Y := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : RegularSpace ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))
    :=
  propLogic137 _ _ _ Shared03.fact821 Shared02.fact921 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : RegularSpace (sp43) :=
  propLogic49 _ _ _ Shared01.fact1091 fact1026 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (unitInterval)) (Y := ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared01.fact180 Shared02.fact922 («conditional_rule.sum-completely-regular»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : CompletelyRegularSpace (sp43) :=
  propLogic49 _ _ _ Shared01.fact1092 fact1028 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (unitInterval)) (Y := ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact1030 : NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared01.fact220 Shared03.fact469 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : TopologyByExample.CountablyParacompactSpace (ℝ × WithTopology Bool ⊤) :=
  have _h2115 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic61 _ _ _ Shared03.fact596 Shared01.fact219
    («conditional_rule.product-indiscrete-countably-paracompact» (X := (ℝ)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : TopologyByExample.CountablyParacompactSpace ((ℝ × WithTopology Bool ⊤)
    ⊕ (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ fact1031 Shared03.fact448 («conditional_rule.sum-countably-paracompact» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : NormalSpace (sp43) :=
  propLogic96 _ _ _ _ _ _ _ _ _ _ _ Shared01.fact1085 Shared01.fact1091 Shared01.fact1116 fact1030
    fact1032 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (unitInterval)) (Y := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic93 _ _ _ Shared02.fact905 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : ¬(CompletelyNormalSpace (sp43)) :=
  propLogic94 _ _ _ _ _ _ _ _ _ fact1034 Shared01.fact1105 Shared01.fact1101 Shared01.fact1083
    («conditional_rule.product-first-countable-not-completely-normal» (X := (unitInterval)) (Y :=
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(PerfectlyNormalSpace (sp43)) :=
  have _h2124 : Nonempty unitInterval := condition1013
  propLogic28 _ _ fact1034 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (unitInterval)) (Y := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1037 : Nonempty TopologyByExample.LongLine := by
  have h2129 : Nonempty TopologyByExample.LongLine := inferInstance
  exact h2129

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  have _h2128 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h2130 : Nonempty TopologyByExample.LongLine := condition1037
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(PreconnectedSpace (sp43)) :=
  have _h2132 : Nonempty unitInterval := condition1013
  have _h2133 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1038 («conditional_rule.product-connected» (X := (unitInterval)) (Y := ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard04
