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
public import LeanPool.TopologyByExample.Spaces.BernsteinNiemytzkiCorkscrew
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.CompleteErdos
public import LeanPool.TopologyByExample.Spaces.ConeLexicographicSquare
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeIrregularLatticeRudin
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeNonUrysohn
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeNonUrysohnRudin
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeRudin
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeUnit
public import LeanPool.TopologyByExample.Spaces.DeletedCorkscrewBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.ErdosClosure
public import LeanPool.TopologyByExample.Spaces.ErdosProfile
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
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
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpcRationals
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RealsContinuumPower
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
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
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.Paracompactness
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
import LeanPool.TopologyByExample.Theorems.SquareConeArcs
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

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard03

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕
    ((OnePoint TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.RealsContinuumPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) (TopologyByExample.RealsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeRudin)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := (TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CorkscrewDispersionTreeRudin)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := (TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := (TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := (TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ×
    (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := (TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := (TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := (TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := (TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := (TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := (TopologyByExample.CorkscrewDispersionTreeRudin) ×
    (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := (unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := (TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := (TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := (TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := (TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (ℕ) ⊕ (TopologyByExample.ClosedExtension (ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (ℕ) ⊕ (TopologyByExample.OpenExtension (ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := TopologyByExample.IndiscreteLoopBlowUp (ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := (TopologyByExample.CompleteErdos) ⊕ (ℚ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp76 := (TopologyByExample.ContinuumCube) ⊕ (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp77 := (ℕ) ⊕ (TopologyByExample.PosetTwoZeros)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp78 := (ℕ) ⊕ (WithTopology (ℝ) ⊤)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T1Space TopologyByExample.CorkscrewDispersionTreeRudin :=
    TopologyByExample.CorkscrewDispersionTreeRudin.t1Space

private theorem condition1 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := by
  have h3 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := inferInstance
  exact h3

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : TopologyByExample.HasClosedPoint
    TopologyByExample.CorkscrewDispersionTreeRudin :=
  have _h4 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  propLogic3 _ _ fact0 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : ¬(T0Space (sp39)) :=
  propLogic47 _ _ fact2 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(T1Space (sp39)) :=
  propLogic1 _ _ fact3 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(T2Space (sp39)) :=
  propLogic1 _ _ fact4 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(T25Space (sp39)) :=
  propLogic1 _ _ fact5 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  propLogic0 _ _ fact6 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : RegularSpace TopologyByExample.CorkscrewDispersionTreeRudin :=
    TopologyByExample.CorkscrewDispersionTreeRudin.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : RegularSpace (sp39) :=
  propLogic81 _ _ _ fact2 fact8 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact10 : T0Space TopologyByExample.CorkscrewDispersionTreeRudin :=
  propLogic3 _ _ fact0 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact11 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin :=
    TopologyByExample.CorkscrewDispersionTreeRudin.stronglyConnectedSpace

private theorem fact12 : ¬(Subsingleton TopologyByExample.CorkscrewDispersionTreeRudin) :=
    TopologyByExample.CorkscrewDispersionTreeRudin.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic12 _ _ _ fact11 fact12 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(CompletelyRegularSpace TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic38 _ _ _ fact10 fact13 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic120 _ _ _ fact2 fact14 («conditional_rule.indiscrete-loop-blowup-completely-regular» (X
    := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : R0Space TopologyByExample.CorkscrewDispersionTreeRudin :=
  propLogic3 _ _ fact0 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(NormalSpace TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic39 _ _ _ fact16 fact14 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(NormalSpace (sp39)) :=
  propLogic84 _ _ _ fact2 fact17 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(CompletelyNormalSpace TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic0 _ _ fact17 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic120 _ _ _ fact2 fact19 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
    TopologyByExample.CorkscrewDispersionTreeRudin.not_countablyMetacompactSpace

private theorem fact22 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic1 _ _ fact21 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(PerfectlyNormalSpace TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic1 _ _ fact22 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic84 _ _ _ fact2 fact23 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : PreconnectedSpace TopologyByExample.CorkscrewDispersionTreeRudin :=
  propLogic3 _ _ fact11 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : PreconnectedSpace (sp39) :=
  propLogic61 _ _ _ fact2 fact25 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : TopologyByExample.HasDispersionPoint
    TopologyByExample.CorkscrewDispersionTreeRudin :=
    TopologyByExample.CorkscrewDispersionTreeRudin.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin :=
  propLogic36 _ _ _ fact0 fact27 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic2 _ _ _ fact28 fact12 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  propLogic84 _ _ _ fact2 fact29 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : TopologyByExample.BiconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin :=
  propLogic3 _ _ fact27 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic12 _ _ _ fact31 fact12 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic120 _ _ _ fact2 fact32 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : ¬(LocallyConnectedSpace TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic11 _ _ _ fact27 fact29 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : ¬(LocallyConnectedSpace (sp39)) :=
  propLogic84 _ _ _ fact2 fact34 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(LocallyPathConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic11 _ _ _ fact25 fact29 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic84 _ _ _ fact2 fact36 («conditional_rule.indiscrete-loop-blowup-locally-path-connected»
    (X := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic47 _ _ fact2 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic24 _ _ fact2 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact39 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  propLogic47 _ _ fact2 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp39)) :=
  propLogic47 _ _ fact2 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X
    := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic0 _ _ fact42 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic1 _ _ fact43 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic47 _ _ fact2 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic0 _ _ fact3 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp39)))

private theorem fact47 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic27 _ _ _ fact8 fact14 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

private theorem fact48 : ¬(WeaklyLocallyCompactSpace (sp39)) :=
  propLogic84 _ _ _ fact2 fact47 («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact»
    (X := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(DiscreteTopology (sp39)) :=
  propLogic0 _ _ fact48 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic0 _ _ fact24 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic0 _ _ fact50 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TopologyByExample.CountablyMetacompactSpace (sp39)) :=
  propLogic120 _ _ _ fact2 fact21 («conditional_rule.indiscrete-loop-blowup-countably-metacompact»
    (X := (TopologyByExample.CorkscrewDispersionTreeRudin)))

private theorem fact53 : ¬(CountablyCompactSpace TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic0 _ _ fact22 (fun _ ↦ «conditional_rule.countably-compact-implies-countably-paracompact»
    (X := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(CompactSpace TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic0 _ _ fact53 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(CompactSpace (sp39)) :=
  propLogic120 _ _ _ fact2 fact54 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(ParacompactSpace TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic1 _ _ fact22 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(ParacompactSpace (sp39)) :=
  propLogic84 _ _ _ fact2 fact56 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

private theorem fact58 : TopologyByExample.HasClosedPoint (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(T0Space (sp22)) :=
  propLogic47 _ _ fact58 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(T1Space (sp22)) :=
  propLogic1 _ _ fact59 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : TopologyByExample.PathPreconnectedSpace (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : TopologyByExample.PathPreconnectedSpace (sp22) :=
  propLogic45 _ _ _ fact58 fact61 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : ¬(TopologyByExample.ArcConnectedSpace (sp22)) :=
  propLogic24 _ _ fact58 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : ¬(T2Space (sp22)) :=
  propLogic10 _ _ _ fact62 fact63 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(T25Space (sp22)) :=
  propLogic1 _ _ fact64 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic0 _ _ fact65 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : RegularSpace (sp47) :=
  propLogic4 _ _ fact8 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : RegularSpace (sp22) :=
  propLogic45 _ _ _ fact58 fact67 («conditional_rule.indiscrete-tail-blowup-regular» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(CompletelyRegularSpace (sp47)) :=
  propLogic107 _ _ fact14 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic44 _ _ _ fact58 fact69 («conditional_rule.indiscrete-tail-blowup-completely-regular» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : ¬(NormalSpace (sp47)) :=
  propLogic32 _ _ fact17 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(NormalSpace (sp22)) :=
  propLogic46 _ _ _ fact58 fact71 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic32 _ _ fact19 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic44 _ _ _ fact58 fact73 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic13 _ _ fact23 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic46 _ _ _ fact58 fact75 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : PreconnectedSpace (sp47) :=
  propLogic3 _ _ fact61 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : PreconnectedSpace (sp22) :=
  propLogic43 _ _ _ fact58 fact77 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(LocallyConnectedSpace (sp47)) :=
  propLogic32 _ _ fact34 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(LocallyConnectedSpace (sp22)) :=
  propLogic46 _ _ _ fact58 fact79 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic32 _ _ fact36 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic46 _ _ _ fact58 fact81 («conditional_rule.indiscrete-tail-blowup-locally-path-connected»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic47 _ _ fact58 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  propLogic24 _ _ fact58 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact84 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic47 _ _ fact58 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic47 _ _ fact58 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic0 _ _ fact87 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic1 _ _ fact64 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic47 _ _ fact58 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic0 _ _ fact59 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp22)))

private theorem fact92 : ¬(WeaklyLocallyCompactSpace (sp47)) :=
  propLogic107 _ _ fact54 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

private theorem fact93 : ¬(WeaklyLocallyCompactSpace (sp22)) :=
  propLogic46 _ _ _ fact58 fact92 («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : ¬(DiscreteTopology (sp22)) :=
  propLogic0 _ _ fact93 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic0 _ _ fact76 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic0 _ _ fact95 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(TopologyByExample.CountablyMetacompactSpace (sp47)) :=
  propLogic107 _ _ fact21 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(TopologyByExample.CountablyMetacompactSpace (sp22)) :=
  propLogic44 _ _ _ fact58 fact97 («conditional_rule.indiscrete-tail-blowup-countably-metacompact»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(CompactSpace (sp47)) :=
  propLogic32 _ _ fact54 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : ¬(CompactSpace (sp22)) :=
  propLogic44 _ _ _ fact58 fact99 («conditional_rule.indiscrete-tail-blowup-compact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(ParacompactSpace (sp47)) :=
  propLogic13 _ _ fact56 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(ParacompactSpace (sp22)) :=
  propLogic46 _ _ _ fact58 fact101 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : T2Space TopologyByExample.S1ClusterCT2NonUrysohnNonCM :=
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : T1Space TopologyByExample.S1ClusterCT2NonUrysohnNonCM :=
  propLogic3 _ _ fact103 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : T0Space TopologyByExample.S1ClusterCT2NonUrysohnNonCM :=
  propLogic3 _ _ fact104 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : T0Space (sp49) :=
  propLogic105 _ _ fact105 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : T1Space (sp49) :=
  propLogic105 _ _ fact104 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : T2Space (sp49) :=
  propLogic4 _ _ fact103 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(T25Space TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM.not_t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(T25Space (sp49)) :=
  propLogic107 _ _ fact109 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic0 _ _ fact109 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  propLogic107 _ _ fact111 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(RegularSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic12 _ _ _ fact105 fact109 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(RegularSpace (sp49)) :=
  propLogic32 _ _ fact113 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(CompletelyRegularSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic38 _ _ _ fact105 fact111 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(CompletelyRegularSpace (sp49)) :=
  propLogic107 _ _ fact115 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM :=
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : TopologyByExample.PseudocompactSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM :=
  propLogic3 _ _ fact117 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic1 _ _ fact119 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(CountablyCompactSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic0 _ _ fact120 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(∀ s : Set TopologyByExample.S1ClusterCT2NonUrysohnNonCM, s.Infinite →
    ∃ x, AccPt x (𝓟 s)) :=
  propLogic7 _ _ _ fact104 fact121 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(NormalSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic39 _ _ _ fact118 fact122 (fun _ _ ↦
    «conditional_rule.normal-pseudocompact-implies-limit-point-compact» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(NormalSpace (sp49)) :=
  propLogic32 _ _ fact123 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(CompletelyNormalSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic0 _ _ fact123 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : ¬(CompletelyNormalSpace (sp49)) :=
  propLogic32 _ _ fact125 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(PerfectlyNormalSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic1 _ _ fact120 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(PerfectlyNormalSpace (sp49)) :=
  propLogic13 _ _ fact127 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : TopologyByExample.PathPreconnectedSpace (sp49) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : PreconnectedSpace (sp49) :=
  propLogic3 _ _ fact129 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : TopologyByExample.ArcConnectedSpace (sp49) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : TopologyByExample.HasDispersionPoint
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM :=
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : TopologyByExample.BiconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM :=
  propLogic3 _ _ fact132 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(Subsingleton TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(PreirreducibleSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic38 _ _ _ fact103 fact134 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : ¬(LocallyConnectedSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic143 _ _ _ _ fact104 fact133 fact135 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : ¬(LocallyConnectedSpace (sp49)) :=
  propLogic32 _ _ fact136 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(LocallyPathConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic1 _ _ fact136 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : ¬(LocallyPathConnectedSpace (sp49)) :=
  propLogic32 _ _ fact138 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact139 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp49)))

private theorem condition141 : Nonempty TopologyByExample.S1ClusterCT2NonUrysohnNonCM := by
  have h260 : Nonempty TopologyByExample.S1ClusterCT2NonUrysohnNonCM := inferInstance
  exact h260

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  have _h261 : Nonempty TopologyByExample.S1ClusterCT2NonUrysohnNonCM := condition141
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic1 _ _ fact142 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  have _h266 : Nonempty TopologyByExample.S1ClusterCT2NonUrysohnNonCM := condition141
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

private theorem fact145 : ¬(Subsingleton (sp49)) :=
  propLogic1 _ _ fact142 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  propLogic48 _ _ _ fact129 fact145 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic0 _ _ fact127 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  propLogic32 _ _ fact147 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(DiscreteTopology (sp49)) :=
  propLogic0 _ _ fact148 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(TotallyDisconnectedSpace (sp49)) :=
  propLogic9 _ _ _ fact130 fact149 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(TotallySeparatedSpace (sp49)) :=
  propLogic0 _ _ fact110 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(ZeroDimensionalSpace (sp49)) :=
  have _h283 : Nonempty TopologyByExample.S1ClusterCT2NonUrysohnNonCM := condition141
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  have _h286 : Nonempty TopologyByExample.S1ClusterCT2NonUrysohnNonCM := condition141
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic0 _ _ fact147 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  propLogic32 _ _ fact154 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(TopologyByExample.CountablyMetacompactSpace (sp49)) :=
  propLogic107 _ _ fact119 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(CompactSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic188 _ _ _ _ fact103 fact133 fact134 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(CompactSpace (sp49)) :=
  propLogic32 _ _ fact157 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(ParacompactSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic1 _ _ fact120 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(ParacompactSpace (sp49)) :=
  propLogic13 _ _ fact159 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : T25Space TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM.t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : T2Space TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
  propLogic3 _ _ fact161 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : T1Space TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
  propLogic3 _ _ fact162 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : T0Space TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
  propLogic3 _ _ fact163 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : T0Space (sp48) :=
  propLogic105 _ _ fact164 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : T1Space (sp48) :=
  propLogic105 _ _ fact163 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : T2Space (sp48) :=
  propLogic4 _ _ fact162 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : T25Space (sp48) :=
  propLogic105 _ _ fact161 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM.stronglyConnectedSpace

private theorem fact170 : ¬(Subsingleton TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic12 _ _ _ fact169 fact170 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic107 _ _ fact171 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(RegularSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(RegularSpace (sp48)) :=
  propLogic32 _ _ fact173 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(CompletelyRegularSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM)
    :=
  propLogic0 _ _ fact173 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(CompletelyRegularSpace (sp48)) :=
  propLogic107 _ _ fact175 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

private theorem fact177 : TopologyByExample.PseudocompactSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
  propLogic3 _ _ fact169 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM.not_countablyMetacompactSpace

private theorem fact179 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic1 _ _ fact178 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(CountablyCompactSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic0 _ _ fact179 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(∀ s : Set TopologyByExample.S1ClusterCUrysohnNonRegNonCM, s.Infinite →
    ∃ x, AccPt x (𝓟 s)) :=
  propLogic7 _ _ _ fact163 fact180 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(NormalSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic39 _ _ _ fact177 fact181 (fun _ _ ↦
    «conditional_rule.normal-pseudocompact-implies-limit-point-compact» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(NormalSpace (sp48)) :=
  propLogic32 _ _ fact182 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(CompletelyNormalSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic0 _ _ fact182 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic32 _ _ fact184 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(PerfectlyNormalSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic1 _ _ fact179 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic13 _ _ fact186 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : PreconnectedSpace (sp48) :=
  propLogic3 _ _ fact188 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : TopologyByExample.ArcConnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : TopologyByExample.HasDispersionPoint
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : TopologyByExample.BiconnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
  propLogic3 _ _ fact191 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(LocallyConnectedSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic54 _ _ _ _ fact192 fact162 fact170 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : ¬(LocallyConnectedSpace (sp48)) :=
  propLogic32 _ _ fact193 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(LocallyPathConnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic1 _ _ fact193 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(LocallyPathConnectedSpace (sp48)) :=
  propLogic32 _ _ fact195 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic0 _ _ fact196 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp48)))

private theorem condition198 : Nonempty TopologyByExample.S1ClusterCUrysohnNonRegNonCM := by
  have h365 : Nonempty TopologyByExample.S1ClusterCUrysohnNonRegNonCM := inferInstance
  exact h365

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  have _h366 : Nonempty TopologyByExample.S1ClusterCUrysohnNonRegNonCM := condition198
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact199 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  have _h371 : Nonempty TopologyByExample.S1ClusterCUrysohnNonRegNonCM := condition198
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

private theorem fact202 : ¬(Subsingleton (sp48)) :=
  propLogic1 _ _ fact199 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic48 _ _ _ fact188 fact202 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic0 _ _ fact173 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic32 _ _ fact204 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact205 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic9 _ _ _ fact189 fact206 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic1 _ _ fact172 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(ZeroDimensionalSpace (sp48)) :=
  have _h388 : Nonempty TopologyByExample.S1ClusterCUrysohnNonRegNonCM := condition198
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  have _h391 : Nonempty TopologyByExample.S1ClusterCUrysohnNonRegNonCM := condition198
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic0 _ _ fact204 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic32 _ _ fact211 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(TopologyByExample.CountablyMetacompactSpace (sp48)) :=
  propLogic107 _ _ fact178 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : ¬(CompactSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic188 _ _ _ _ fact162 fact192 fact170 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(CompactSpace (sp48)) :=
  propLogic32 _ _ fact214 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(ParacompactSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic1 _ _ fact179 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : ¬(ParacompactSpace (sp48)) :=
  propLogic13 _ _ fact216 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(T0Space (sp21)) :=
  propLogic47 _ _ fact58 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : ¬(T1Space (sp21)) :=
  propLogic1 _ _ fact218 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : ¬(T2Space (sp21)) :=
  propLogic1 _ _ fact219 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(T25Space (sp21)) :=
  propLogic1 _ _ fact220 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic0 _ _ fact221 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : RegularSpace (sp21) :=
  propLogic45 _ _ _ fact58 fact67 («conditional_rule.indiscrete-loop-blowup-regular» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic44 _ _ _ fact58 fact69 («conditional_rule.indiscrete-loop-blowup-completely-regular» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : ¬(NormalSpace (sp21)) :=
  propLogic46 _ _ _ fact58 fact71 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic44 _ _ _ fact58 fact73 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic46 _ _ _ fact58 fact75 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : PreconnectedSpace (sp21) :=
  propLogic43 _ _ _ fact58 fact77 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : TopologyByExample.PathPreconnectedSpace (sp21) :=
  propLogic45 _ _ _ fact58 fact61 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : TopologyByExample.ArcConnectedSpace (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : TopologyByExample.ArcConnectedSpace (sp21) :=
  propLogic43 _ _ _ fact58 fact230 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : ¬(LocallyConnectedSpace (sp21)) :=
  propLogic46 _ _ _ fact58 fact79 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic46 _ _ _ fact58 fact81 («conditional_rule.indiscrete-loop-blowup-locally-path-connected»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic47 _ _ fact58 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  propLogic24 _ _ fact58 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact235 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic47 _ _ fact58 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic47 _ _ fact58 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic0 _ _ fact238 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic1 _ _ fact239 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic47 _ _ fact58 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic0 _ _ fact218 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(WeaklyLocallyCompactSpace (sp21)) :=
  propLogic46 _ _ _ fact58 fact92 («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact244 : ¬(DiscreteTopology (sp21)) :=
  propLogic0 _ _ fact243 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic0 _ _ fact227 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic0 _ _ fact245 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(TopologyByExample.CountablyMetacompactSpace (sp21)) :=
  propLogic44 _ _ _ fact58 fact97 («conditional_rule.indiscrete-loop-blowup-countably-metacompact»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(CompactSpace (sp21)) :=
  propLogic44 _ _ _ fact58 fact99 («conditional_rule.indiscrete-loop-blowup-compact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : ¬(ParacompactSpace (sp21)) :=
  propLogic46 _ _ _ fact58 fact101 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : T0Space (sp47) :=
  propLogic105 _ _ fact10 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : T1Space (sp47) :=
  propLogic105 _ _ fact0 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : T25Space TopologyByExample.CorkscrewDispersionTreeRudin :=
  propLogic36 _ _ _ fact10 fact8 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : T2Space TopologyByExample.CorkscrewDispersionTreeRudin :=
  propLogic3 _ _ fact252 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : T2Space (sp47) :=
  propLogic4 _ _ fact253 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : T25Space (sp47) :=
  propLogic105 _ _ fact252 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic107 _ _ fact13 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic0 _ _ fact81 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  have _h488 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact258 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  have _h493 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : ¬(Subsingleton (sp47)) :=
  propLogic1 _ _ fact258 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic48 _ _ _ fact61 fact261 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic0 _ _ fact23 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic32 _ _ fact263 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact264 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic9 _ _ _ fact77 fact265 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact256 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(ZeroDimensionalSpace (sp47)) :=
  have _h510 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  have _h513 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic0 _ _ fact263 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic32 _ _ fact270 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : T2Space TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : T1Space TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
  propLogic3 _ _ fact272 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : T0Space TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
  propLogic3 _ _ fact273 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : T0Space ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared00.fact162 Shared00.fact976 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : T0Space (sp6) :=
  propLogic158 _ _ _ fact274 fact275 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : T1Space ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared00.fact167 Shared00.fact975 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : T1Space (sp6) :=
  propLogic158 _ _ _ fact273 fact277 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : T2Space ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared00.fact176 Shared00.fact967 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : T2Space (sp6) :=
  propLogic158 _ _ _ fact272 fact279 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted.functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : T25Space TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
  propLogic4 _ _ fact281 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

private theorem fact283 : T25Space ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared00.fact192 Shared00.fact985 («conditional_rule.sum-urysohn» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : T25Space (sp6) :=
  propLogic158 _ _ _ fact282 fact283 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

private theorem fact285 : TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared00.fact163 Shared00.fact977
    («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : TopologyByExample.FunctionallyHausdorffSpace (sp6) :=
  propLogic158 _ _ _ fact281 fact285 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : RegularSpace TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
    inferInstance

private theorem fact288 : RegularSpace ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared03.fact366 Shared00.fact983 («conditional_rule.sum-regular» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : RegularSpace (sp6) :=
  propLogic158 _ _ _ fact287 fact288 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(CompletelyRegularSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted.not_completelyRegularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic159 _ _ _ fact290 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : R0Space TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
  propLogic3 _ _ fact287 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : ¬(NormalSpace TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic39 _ _ _ fact292 fact290 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : ¬(NormalSpace (sp6)) :=
  propLogic159 _ _ _ fact293 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(CompletelyNormalSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic0 _ _ fact293 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic159 _ _ _ fact295 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(PerfectlyNormalSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic1 _ _ fact295 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic159 _ _ _ fact297 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition299 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := by
  have h566 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := inferInstance
  exact h566

private theorem condition300 : Nonempty (OnePoint TopologyByExample.LongRay) := by
  have h569 : Nonempty (OnePoint TopologyByExample.LongRay) := inferInstance
  exact h569

private theorem condition301 : Nonempty ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) := by
  have h570 : Nonempty (OnePoint TopologyByExample.LongRay) := condition300
  let : Nonempty (OnePoint TopologyByExample.LongRay) := h570
  have h568 : Nonempty ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) := inferInstance
  exact h568

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact302 : ¬(PreconnectedSpace (sp6)) :=
  have _h567 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h571 : Nonempty ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) := condition301
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(TopologyByExample.PathPreconnectedSpace (sp6)) :=
  have _h574 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h575 : Nonempty ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) := condition301
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic0 _ _ fact303 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : LocallyPathConnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : LocallyConnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
  propLogic3 _ _ fact305 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

private theorem fact307 : LocallyConnectedSpace ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared00.fact178 Shared00.fact982 («conditional_rule.sum-locally-connected» (X
    := (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : LocallyConnectedSpace (sp6) :=
  propLogic158 _ _ _ fact306 fact307 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower))) :=
  propLogic100 _ _ _ Shared03.fact361 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic157 _ _ _ fact309 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))) :=
  propLogic100 _ _ _ Shared00.fact177 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic157 _ _ _ fact311 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic0 _ _ fact302 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic27 _ _ _ fact287 fact290 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(DiscreteTopology
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic0 _ _ fact314 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic10 _ _ _ fact305 fact315 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic159 _ _ _ fact316 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic12 _ _ _ fact278 fact317 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  have _h606 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h607 : Nonempty ((OnePoint TopologyByExample.LongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) := condition301
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : PreconnectedSpace TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted
    := TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted.preconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : ¬(TotallyDisconnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic9 _ _ _ fact320 fact315 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic159 _ _ _ fact321 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : ¬(TotallySeparatedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic1 _ _ fact321 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic159 _ _ _ fact323 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(ZeroDimensionalSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic1 _ _ fact290 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic159 _ _ _ fact325 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
  propLogic49 _ _ _ fact272 fact305 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic27 _ _ _ fact327 fact315 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic159 _ _ _ fact328 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact330 : ¬(DiscreteTopology (sp6)) :=
  propLogic159 _ _ _ fact315 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : ¬(ParacompactSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic39 _ _ _ fact272 fact293 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic0 _ _ fact331 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic159 _ _ _ fact332 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic0 _ _ fact332 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic159 _ _ _ fact334 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

private theorem fact336 : ¬(TopologyByExample.CountablyMetacompactSpace ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))) :=
  propLogic97 _ _ _ Shared00.fact972 («conditional_rule.sum-countably-metacompact» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(TopologyByExample.CountablyMetacompactSpace (sp6)) :=
  propLogic157 _ _ _ fact336 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(CompactSpace TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic0 _ _ fact314 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(CompactSpace (sp6)) :=
  propLogic159 _ _ _ fact338 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(ParacompactSpace (sp6)) :=
  propLogic159 _ _ _ fact331 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))

private theorem fact341 : TopologyByExample.HasClosedPoint
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
  have _h651 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  propLogic3 _ _ fact273 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : TopologyByExample.HasClosedPoint ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact337 Shared00.fact979 (fun _ _ ↦
    «conditional_rule.product-has-closed-point» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : T0Space ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ Shared00.fact162 Shared00.fact976 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : T0Space (sp3) :=
  propLogic160 _ _ _ _ _ fact341 fact342 fact274 fact343 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : T1Space ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ Shared00.fact167 Shared00.fact975 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : T1Space (sp3) :=
  propLogic160 _ _ _ _ _ fact341 fact342 fact273 fact345 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : T2Space ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ Shared00.fact176 Shared00.fact967 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : T2Space (sp3) :=
  propLogic160 _ _ _ _ _ fact341 fact342 fact272 fact347 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

private theorem fact349 : T25Space ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ Shared00.fact192 Shared00.fact985 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : T25Space (sp3) :=
  propLogic160 _ _ _ _ _ fact341 fact342 fact282 fact349 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

private theorem fact351 : TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ Shared00.fact163 Shared00.fact977 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : TopologyByExample.FunctionallyHausdorffSpace (sp3) :=
  propLogic161 _ _ _ _ _ fact341 fact342 fact281 fact351
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

private theorem fact353 : RegularSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact366 Shared00.fact983 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : RegularSpace (sp3) :=
  propLogic160 _ _ _ _ _ fact341 fact342 fact287 fact353 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic164 _ _ _ _ _ fact341 fact342 fact290 («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : ¬(NormalSpace (sp3)) :=
  propLogic162 _ _ _ _ _ fact341 fact342 fact293 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic164 _ _ _ _ _ fact341 fact342 fact295 («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic162 _ _ _ _ _ fact341 fact342 fact297 («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

private theorem fact359 : PreconnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact351 Shared00.fact971 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : PreconnectedSpace (sp3) :=
  propLogic161 _ _ _ _ _ fact341 fact342 fact320 fact359 («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

private theorem condition361 : Nonempty TopologyByExample.RealsContinuumPower := by
  have h693 : Nonempty TopologyByExample.RealsContinuumPower := inferInstance
  exact h693

private theorem fact362 : ¬(TopologyByExample.PathPreconnectedSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))) :=
  have _h692 : Nonempty (OnePoint TopologyByExample.LongRay) := condition300
  have _h694 : Nonempty TopologyByExample.RealsContinuumPower := condition361
  propLogic100 _ _ _ Shared03.fact338 («conditional_rule.product-path-connected» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(TopologyByExample.PathPreconnectedSpace (sp3)) :=
  propLogic163 _ _ _ _ _ fact341 fact342 fact362 («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

private theorem fact364 : ¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))) :=
  propLogic0 _ _ fact362 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(TopologyByExample.ArcConnectedSpace (sp3)) :=
  propLogic165 _ _ _ _ _ fact341 fact342 fact364 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

private theorem fact366 : LocallyConnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ Shared00.fact178 Shared00.fact982 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : LocallyConnectedSpace (sp3) :=
  propLogic160 _ _ _ _ _ fact341 fact342 fact306 fact366
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

private theorem fact368 : ¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))) :=
  have _h707 : Nonempty (OnePoint TopologyByExample.LongRay) := condition300
  have _h708 : Nonempty TopologyByExample.RealsContinuumPower := condition361
  propLogic100 _ _ _ Shared03.fact361 («conditional_rule.product-locally-path-connected» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic163 _ _ _ _ _ fact341 fact342 fact368 («conditional_rule.wedge-locally-path-connected»
    (X := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

private theorem fact370 : ¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))) :=
  propLogic0 _ _ fact368 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic163 _ _ _ _ _ fact341 fact342 fact370 («conditional_rule.wedge-locally-arc-connected» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

private theorem fact372 : ¬(TopologyByExample.BiconnectedSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))) :=
  propLogic167 _ _ _ Shared00.fact187 Shared00.fact984
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

private theorem fact373 : ¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))) :=
  propLogic1 _ _ fact372 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition374 : Nontrivial TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
    by
  have h720 : Nontrivial TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := inferInstance
  exact h720

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  have _h721 : Nontrivial TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition374
  propLogic110 _ _ _ _ _ _ fact341 fact342 fact320 fact359 fact373
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact375 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(Subsingleton TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic1 _ _ fact315 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic66 _ _ _ fact281 fact377 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic162 _ _ _ _ _ fact341 fact342 fact378 («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic162 _ _ _ _ _ fact341 fact342 fact316
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic162 _ _ _ _ _ fact341 fact342 fact321 («conditional_rule.wedge-totally-disconnected» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic162 _ _ _ _ _ fact341 fact342 fact323 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic162 _ _ _ _ _ fact341 fact342 fact325 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic162 _ _ _ _ _ fact341 fact342 fact328 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(DiscreteTopology (sp3)) :=
  propLogic164 _ _ _ _ _ fact341 fact342 fact315 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic162 _ _ _ _ _ fact341 fact342 fact332 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic164 _ _ _ _ _ fact341 fact342 fact334 («conditional_rule.wedge-completely-metrizable» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(TopologyByExample.CountablyMetacompactSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))) :=
  have _h749 : Nonempty (OnePoint TopologyByExample.LongRay) := condition300
  propLogic28 _ _ Shared00.fact972 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(TopologyByExample.CountablyMetacompactSpace (sp3)) :=
  propLogic165 _ _ _ _ _ fact341 fact342 fact388 («conditional_rule.wedge-countably-metacompact» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(CompactSpace (sp3)) :=
  propLogic164 _ _ _ _ _ fact341 fact342 fact338 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(ParacompactSpace (sp3)) :=
  propLogic162 _ _ _ _ _ fact341 fact342 fact331 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.OpenExtension
    (CofiniteTopology ℕ))) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (CofiniteTopology ℕ)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : T2Space TopologyByExample.ConeLexicographicSquare :=
    TopologyByExample.ConeLexicographicSquare.instT2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : T1Space TopologyByExample.ConeLexicographicSquare :=
  propLogic3 _ _ fact394 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition396 : Nonempty TopologyByExample.ConeLexicographicSquare := by
  have h765 : Nonempty TopologyByExample.ConeLexicographicSquare := inferInstance
  exact h765

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : TopologyByExample.HasClosedPoint
    TopologyByExample.ConeLexicographicSquare :=
  have _h766 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic3 _ _ fact395 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact398 : T0Space (TopologyByExample.OpenExtension (CofiniteTopology ℕ)) :=
  propLogic14 _ _ Shared02.fact202 («conditional_rule.open-extension-t0» (X := (CofiniteTopology
    ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : T0Space TopologyByExample.ConeLexicographicSquare :=
  propLogic3 _ _ fact395 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact400 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic113 _ _ _ _ _ fact393 fact397 fact398 fact399 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : T0Space (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact990 fact400
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem condition402 : Nonempty (CofiniteTopology ℕ) := by
  have h778 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h778
  have h777 : Nonempty (CofiniteTopology ℕ) := (by
    let X := ℕ
    let h_infinite := h778
    exact (inferInstance))
  exact h777

private theorem fact403 : ¬(T1Space (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) :=
  have _h779 : Nonempty (CofiniteTopology ℕ) := condition402
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (CofiniteTopology ℕ)))

private theorem fact404 : ¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic149 _ _ _ _ _ fact393 fact397 fact403 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(T1Space (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact392 fact404 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem fact406 : ¬(T2Space (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) :=
  have _h786 : Nonempty (CofiniteTopology ℕ) := condition402
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (CofiniteTopology ℕ)))

private theorem fact407 : ¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic149 _ _ _ _ _ fact393 fact397 fact406 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : ¬(T2Space (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact392 fact407 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem fact409 : ¬(T25Space (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) :=
  have _h793 : Nonempty (CofiniteTopology ℕ) := condition402
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic149 _ _ _ _ _ fact393 fact397 fact409 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(T25Space (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact392 fact410 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem fact412 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) :=
  have _h800 : Nonempty (CofiniteTopology ℕ) := condition402
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic111 _ _ _ _ _ fact393 fact397 fact412 («conditional_rule.wedge-functionally-hausdorff»
    (X := (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic192 _ _ _ _ _ Shared01.fact369 fact392 fact413
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem fact415 : ¬(RegularSpace (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) :=
  have _h807 : Nonempty (CofiniteTopology ℕ) := condition402
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (CofiniteTopology ℕ)))

private theorem fact416 : ¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic149 _ _ _ _ _ fact393 fact397 fact415 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(RegularSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact392 fact416 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (CofiniteTopology ℕ))) :=
  have _h814 : Nonempty (CofiniteTopology ℕ) := condition402
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (CofiniteTopology
    ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic111 _ _ _ _ _ fact393 fact397 fact418 («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(CompletelyRegularSpace (sp1)) :=
  propLogic192 _ _ _ _ _ Shared01.fact369 fact392 fact419
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem fact421 : NormalSpace (TopologyByExample.OpenExtension (CofiniteTopology ℕ)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : CompactSpace TopologyByExample.ConeLexicographicSquare :=
    TopologyByExample.ConeLexicographicSquare.instCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : NormalSpace TopologyByExample.ConeLexicographicSquare :=
  propLogic6 _ _ _ fact422 fact394 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact424 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic113 _ _ _ _ _ fact393 fact397 fact421 fact423 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : NormalSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact387 fact424
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(CompletelyNormalSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact381
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact382
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : PreconnectedSpace (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.ConeLexicographicSquare :=
    TopologyByExample.ConeLexicographicSquare.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ConeLexicographicSquare :=
  propLogic4 _ _ fact429 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : PreconnectedSpace TopologyByExample.ConeLexicographicSquare :=
  propLogic3 _ _ fact430 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact432 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic109 _ _ _ _ _ fact393 fact397 fact428 fact431 («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : PreconnectedSpace (sp1) :=
  propLogic185 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact370 fact432
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (CofiniteTopology ℕ)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (CofiniteTopology ℕ)))

private theorem fact435 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic113 _ _ _ _ _ fact393 fact397 fact434 fact430 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact372 fact435
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem fact437 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (CofiniteTopology ℕ))) :=
  have _h849 : Nonempty (CofiniteTopology ℕ) := condition402
  propLogic24 _ _ Shared02.fact207
    («conditional_rule.open-extension-not-arc-connected-of-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic111 _ _ _ _ _ fact393 fact397 fact437 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : ¬(TopologyByExample.ArcConnectedSpace (sp1)) :=
  propLogic192 _ _ _ _ _ Shared01.fact369 fact392 fact438 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem fact440 : LocallyConnectedSpace (TopologyByExample.OpenExtension (CofiniteTopology
    ℕ)) :=
  propLogic14 _ _ Shared02.fact199 («conditional_rule.open-extension-locally-connected» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : LocallyConnectedSpace TopologyByExample.ConeLexicographicSquare :=
    TopologyByExample.ConeLexicographicSquare.instLocallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic113 _ _ _ _ _ fact393 fact397 fact440 fact441
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension
    (CofiniteTopology ℕ))) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : LocallyConnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact402 fact442
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(LocallyPathConnectedSpace TopologyByExample.ConeLexicographicSquare)
    := TopologyByExample.ConeLexicographicSquare.not_locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic112 _ _ _ _ _ fact393 fact397 fact444 («conditional_rule.wedge-locally-path-connected»
    (X := (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact392 fact445
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ConeLexicographicSquare) :=
  propLogic0 _ _ fact444 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact448 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic112 _ _ _ _ _ fact393 fact397 fact447 («conditional_rule.wedge-locally-arc-connected» (X
    := (TopologyByExample.OpenExtension (CofiniteTopology ℕ))) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact392 fact448
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem fact450 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic8 _ _ _ fact442 fact445 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem condition451 : Nontrivial TopologyByExample.RudinArcSpace := by
  have h872 : Nontrivial TopologyByExample.RudinArcSpace := inferInstance
  exact h872

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  have _h873 : Nontrivial TopologyByExample.RudinArcSpace := condition451
  propLogic110 _ _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact370 fact432 fact450
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact452 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact997
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact999
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact998
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact1000
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact1002
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact995
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : ¬(DiscreteTopology (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact989
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact986
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact987
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : ¬(TopologyByExample.CountablyMetacompactSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : ¬(CompactSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : ¬(ParacompactSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact392 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))

private theorem fact466 : TopologyByExample.HasClosedPoint
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact397 Shared00.fact979 (fun _ _ ↦ «conditional_rule.product-has-closed-point»
    (X := (TopologyByExample.ConeLexicographicSquare)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

private theorem fact467 : T0Space ((TopologyByExample.ConeLexicographicSquare) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact399 Shared00.fact976 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.ConeLexicographicSquare)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : T0Space (sp2) :=
  propLogic160 _ _ _ _ _ fact341 fact466 fact274 fact467 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : T1Space ((TopologyByExample.ConeLexicographicSquare) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact395 Shared00.fact975 (fun _ _ ↦ «conditional_rule.product-t1.forward» (X :=
    (TopologyByExample.ConeLexicographicSquare)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : T1Space (sp2) :=
  propLogic160 _ _ _ _ _ fact341 fact466 fact273 fact469 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

private theorem fact471 : T2Space ((TopologyByExample.ConeLexicographicSquare) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact394 Shared00.fact967 (fun _ _ ↦ «conditional_rule.product-t2.forward» (X :=
    (TopologyByExample.ConeLexicographicSquare)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : T2Space (sp2) :=
  propLogic160 _ _ _ _ _ fact341 fact466 fact272 fact471 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : WeaklyLocallyCompactSpace TopologyByExample.ConeLexicographicSquare :=
  propLogic4 _ _ fact422 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : RegularSpace TopologyByExample.ConeLexicographicSquare :=
  propLogic5 _ _ _ fact394 fact473 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : T25Space TopologyByExample.ConeLexicographicSquare :=
  propLogic36 _ _ _ fact399 fact474 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact476 : T25Space ((TopologyByExample.ConeLexicographicSquare) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact475 Shared00.fact985 (fun _ _ ↦ «conditional_rule.product-urysohn.forward»
    (X := (TopologyByExample.ConeLexicographicSquare)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : T25Space (sp2) :=
  propLogic160 _ _ _ _ _ fact341 fact466 fact282 fact476 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

private theorem fact478 : TopologyByExample.RealcompactSpace
    TopologyByExample.ConeLexicographicSquare :=
  propLogic6 _ _ _ fact422 fact394 (fun _ _ ↦
    «conditional_rule.compact-hausdorff-implies-realcompact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : CompletelyRegularSpace TopologyByExample.ConeLexicographicSquare :=
  propLogic3 _ _ fact478 (fun _ ↦ «conditional_rule.realcompact-implies-completely-regular» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ConeLexicographicSquare :=
  propLogic6 _ _ _ fact479 fact399 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact481 : TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact480 Shared00.fact977 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.ConeLexicographicSquare)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : TopologyByExample.FunctionallyHausdorffSpace (sp2) :=
  propLogic161 _ _ _ _ _ fact341 fact466 fact281 fact481
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

private theorem fact483 : RegularSpace ((TopologyByExample.ConeLexicographicSquare) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact474 Shared00.fact983 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (TopologyByExample.ConeLexicographicSquare)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : RegularSpace (sp2) :=
  propLogic160 _ _ _ _ _ fact341 fact466 fact287 fact483 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic164 _ _ _ _ _ fact341 fact466 fact290 («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(NormalSpace (sp2)) :=
  propLogic162 _ _ _ _ _ fact341 fact466 fact293 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(CompletelyNormalSpace (sp2)) :=
  propLogic164 _ _ _ _ _ fact341 fact466 fact295 («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic162 _ _ _ _ _ fact341 fact466 fact297 («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

private theorem fact489 : PreconnectedSpace ((TopologyByExample.ConeLexicographicSquare) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact431 Shared00.fact971 (fun _ _ ↦ «conditional_rule.product-connected.forward»
    (X := (TopologyByExample.ConeLexicographicSquare)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : PreconnectedSpace (sp2) :=
  propLogic161 _ _ _ _ _ fact341 fact466 fact320 fact489 («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
  propLogic41 _ _ _ fact320 fact305 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

private theorem fact492 : TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact430 Shared00.fact968 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.ConeLexicographicSquare)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic160 _ _ _ _ _ fact341 fact466 fact491 fact492 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
  propLogic49 _ _ _ fact272 fact491 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

private theorem fact495 : TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact429 Shared00.fact969 (fun _ _ ↦ «conditional_rule.product-arc-connected» (X
    := (TopologyByExample.ConeLexicographicSquare)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : TopologyByExample.ArcConnectedSpace (sp2) :=
  propLogic161 _ _ _ _ _ fact341 fact466 fact494 fact495 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

private theorem fact497 : LocallyConnectedSpace ((TopologyByExample.ConeLexicographicSquare) ×
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic5 _ _ _ fact441 Shared00.fact982 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.ConeLexicographicSquare)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : LocallyConnectedSpace (sp2) :=
  propLogic160 _ _ _ _ _ fact341 fact466 fact306 fact497
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

private theorem fact499 : ¬(LocallyPathConnectedSpace ((TopologyByExample.ConeLexicographicSquare)
    × (TopologyByExample.RealsContinuumPower))) :=
  have _h969 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  have _h970 : Nonempty TopologyByExample.RealsContinuumPower := condition361
  propLogic100 _ _ _ fact444 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic163 _ _ _ _ _ fact341 fact466 fact499 («conditional_rule.wedge-locally-path-connected»
    (X := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

private theorem fact501 : ¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))) :=
  propLogic0 _ _ fact499 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic163 _ _ _ _ _ fact341 fact466 fact501 («conditional_rule.wedge-locally-arc-connected» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ConeLexicographicSquare) :=
  propLogic8 _ _ _ fact441 fact444 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(Subsingleton TopologyByExample.ConeLexicographicSquare) :=
  have _h983 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic1 _ _ fact503 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.ConeLexicographicSquare)))

private theorem fact505 : ¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))) :=
  propLogic167 _ _ _ fact504 Shared00.fact984
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.ConeLexicographicSquare)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))) :=
  propLogic1 _ _ fact505 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  have _h987 : Nontrivial TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition374
  propLogic110 _ _ _ _ _ _ fact341 fact466 fact320 fact489 fact506
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact507 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic162 _ _ _ _ _ fact341 fact466 fact378 («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic162 _ _ _ _ _ fact341 fact466 fact316
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic162 _ _ _ _ _ fact341 fact466 fact321 («conditional_rule.wedge-totally-disconnected» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic162 _ _ _ _ _ fact341 fact466 fact323 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic162 _ _ _ _ _ fact341 fact466 fact325 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic162 _ _ _ _ _ fact341 fact466 fact328 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : ¬(DiscreteTopology (sp2)) :=
  propLogic164 _ _ _ _ _ fact341 fact466 fact315 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic162 _ _ _ _ _ fact341 fact466 fact332 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic164 _ _ _ _ _ fact341 fact466 fact334 («conditional_rule.wedge-completely-metrizable» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

private theorem fact518 : ¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))) :=
  have _h1011 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic28 _ _ Shared00.fact972 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.ConeLexicographicSquare)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : ¬(TopologyByExample.CountablyMetacompactSpace (sp2)) :=
  propLogic165 _ _ _ _ _ fact341 fact466 fact518 («conditional_rule.wedge-countably-metacompact» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(CompactSpace (sp2)) :=
  propLogic164 _ _ _ _ _ fact341 fact466 fact338 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : ¬(ParacompactSpace (sp2)) :=
  propLogic162 _ _ _ _ _ fact341 fact466 fact331 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))

private theorem fact522 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (sp51) (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (sp51)) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : TopologyByExample.HasClosedPoint (sp51) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : T0Space (sp51) :=
  propLogic14 _ _ fact399 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact525 : T0Space (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic113 _ _ _ _ _ fact523 fact397 fact524 fact399 («conditional_rule.wedge-t0» (X := (sp51))
    (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : T0Space (sp0) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact990 fact525
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(T1Space (sp51)) :=
  have _h1031 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact528 : ¬(T1Space (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic149 _ _ _ _ _ fact523 fact397 fact527 («conditional_rule.wedge-t1» (X := (sp51)) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : ¬(T1Space (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact522 fact528 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(T2Space (sp51)) :=
  have _h1038 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact531 : ¬(T2Space (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic149 _ _ _ _ _ fact523 fact397 fact530 («conditional_rule.wedge-t2» (X := (sp51)) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : ¬(T2Space (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact522 fact531 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(T25Space (sp51)) :=
  have _h1045 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact534 : ¬(T25Space (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic149 _ _ _ _ _ fact523 fact397 fact533 («conditional_rule.wedge-urysohn» (X := (sp51)) (Y
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(T25Space (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact522 fact534 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp51)) :=
  have _h1052 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact537 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic111 _ _ _ _ _ fact523 fact397 fact536 («conditional_rule.wedge-functionally-hausdorff»
    (X := (sp51)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic192 _ _ _ _ _ Shared01.fact369 fact522 fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(RegularSpace (sp51)) :=
  have _h1059 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact540 : ¬(RegularSpace (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic149 _ _ _ _ _ fact523 fact397 fact539 («conditional_rule.wedge-regular» (X := (sp51)) (Y
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(RegularSpace (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact522 fact540 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.RudinArcSpace)) (Y := (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(CompletelyRegularSpace (sp51)) :=
  have _h1066 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact543 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic111 _ _ _ _ _ fact523 fact397 fact542 («conditional_rule.wedge-completely-regular» (X :=
    (sp51)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic192 _ _ _ _ _ Shared01.fact369 fact522 fact543
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : NormalSpace (sp51) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact546 : NormalSpace (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic113 _ _ _ _ _ fact523 fact397 fact545 fact423 («conditional_rule.wedge-normal» (X :=
    (sp51)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : NormalSpace (sp0) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact387 fact546
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact381
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact382
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : PreconnectedSpace (sp51) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : PreconnectedSpace (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic109 _ _ _ _ _ fact523 fact397 fact550 fact431 («conditional_rule.wedge-connected» (X :=
    (sp51)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : PreconnectedSpace (sp0) :=
  propLogic185 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact370 fact551
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : TopologyByExample.PathPreconnectedSpace (sp51) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic113 _ _ _ _ _ fact523 fact397 fact553 fact430 («conditional_rule.wedge-path-connected»
    (X := (sp51)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact372 fact554
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ConeLexicographicSquare) :=
  propLogic48 _ _ _ fact430 fact504 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : TopologyByExample.ArcConnectedSpace (sp51) :=
  propLogic91 _ _ _ fact429 fact556
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact558 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (sp51) (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic109 _ _ _ _ _ fact523 fact397 fact557 fact429 («conditional_rule.wedge-arc-connected» (X
    := (sp51)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : TopologyByExample.ArcConnectedSpace (sp0) :=
  propLogic185 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact373 fact558
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : LocallyConnectedSpace (sp51) :=
  propLogic14 _ _ fact441 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare)) :=
  propLogic113 _ _ _ _ _ fact523 fact397 fact560 fact441
    («conditional_rule.wedge-locally-connected» (X := (sp51)) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : LocallyConnectedSpace (sp0) :=
  propLogic184 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact402 fact561
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

private theorem fact563 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (sp51)
    (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic112 _ _ _ _ _ fact523 fact397 fact444 («conditional_rule.wedge-locally-path-connected»
    (X := (sp51)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact522 fact563
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

private theorem fact565 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic112 _ _ _ _ _ fact523 fact397 fact447 («conditional_rule.wedge-locally-arc-connected» (X
    := (sp51)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic191 _ _ _ _ _ Shared01.fact369 fact522 fact565
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

private theorem fact567 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))) :=
  propLogic8 _ _ _ fact561 fact563 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  have _h1117 : Nontrivial TopologyByExample.RudinArcSpace := condition451
  propLogic110 _ _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact370 fact551 fact567
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic1 _ _ fact568 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact997
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact999
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y
    := (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact998
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact1000
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact1002
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact995
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(DiscreteTopology (sp0)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact989
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact986
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact987
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(CompactSpace (sp0)) :=
  propLogic187 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(ParacompactSpace (sp0)) :=
  propLogic186 _ _ _ _ _ Shared01.fact369 fact522 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RudinArcSpace)) (Y :=
    (TopologyByExample.ClosedPointWedge (sp51) (TopologyByExample.ConeLexicographicSquare))))

private theorem fact582 : T0Space ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared03.fact38 Shared00.fact976 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : T0Space (sp8) :=
  propLogic137 _ _ _ fact274 fact582 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

private theorem fact584 : T1Space ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared03.fact27 Shared00.fact975 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : T1Space (sp8) :=
  propLogic137 _ _ _ fact273 fact584 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

private theorem fact586 : T2Space ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared03.fact26 Shared00.fact967 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : T2Space (sp8) :=
  propLogic137 _ _ _ fact272 fact586 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

private theorem fact588 : T25Space ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared03.fact25 Shared00.fact985 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : T25Space (sp8) :=
  propLogic137 _ _ _ fact282 fact588 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

private theorem fact590 : TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared03.fact24 Shared00.fact977
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : TopologyByExample.FunctionallyHausdorffSpace (sp8) :=
  propLogic137 _ _ _ fact281 fact590 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

private theorem fact592 : RegularSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared03.fact0 Shared00.fact983 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : RegularSpace (sp8) :=
  propLogic137 _ _ _ fact287 fact592 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(CompletelyRegularSpace (sp8)) :=
  propLogic68 _ _ _ fact290 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(NormalSpace (sp8)) :=
  propLogic68 _ _ _ fact293 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(CompletelyNormalSpace (sp8)) :=
  propLogic68 _ _ _ fact295 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic68 _ _ _ fact297 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

private theorem condition598 : Nonempty TopologyByExample.Butterfly := by
  have h1180 : Nonempty TopologyByExample.Butterfly := inferInstance
  exact h1180

private theorem condition599 : Nonempty ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)) := by
  have h1181 : Nonempty TopologyByExample.Butterfly := condition598
  let : Nonempty TopologyByExample.Butterfly := h1181
  have h1179 : Nonempty ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.RealsContinuumPower))
    := inferInstance
  exact h1179

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : ¬(PreconnectedSpace (sp8)) :=
  have _h1178 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h1182 : Nonempty ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.RealsContinuumPower))
    := condition599
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : ¬(TopologyByExample.PathPreconnectedSpace (sp8)) :=
  have _h1185 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h1186 : Nonempty ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.RealsContinuumPower))
    := condition599
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic0 _ _ fact601 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp8)))

private theorem fact603 : LocallyConnectedSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared03.fact33 Shared00.fact982 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.Butterfly)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : LocallyConnectedSpace (sp8) :=
  propLogic137 _ _ _ fact306 fact603 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

private theorem fact605 : LocallyPathConnectedSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared03.fact32 Shared00.fact980
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : LocallyPathConnectedSpace (sp8) :=
  propLogic137 _ _ _ fact305 fact605 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

private theorem fact607 : TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.RealsContinuumPower)) :=
  propLogic138 _ _ _ Shared03.fact2 Shared00.fact981 («conditional_rule.sum-locally-arc-connected»
    (X := (TopologyByExample.Butterfly)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : TopologyByExample.LocallyArcConnectedSpace (sp8) :=
  propLogic137 _ _ _ fact327 fact607 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  propLogic0 _ _ fact600 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic68 _ _ _ fact316 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic12 _ _ _ fact585 fact610 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  have _h1209 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h1210 : Nonempty ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.RealsContinuumPower))
    := condition599
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic68 _ _ _ fact321 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic68 _ _ _ fact323 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic68 _ _ _ fact325 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic68 _ _ _ fact328 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(DiscreteTopology (sp8)) :=
  propLogic68 _ _ _ fact315 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic68 _ _ _ fact332 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic68 _ _ _ fact334 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.RealsContinuumPower))) :=
  propLogic97 _ _ _ Shared00.fact972 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : ¬(TopologyByExample.CountablyMetacompactSpace (sp8)) :=
  propLogic93 _ _ _ fact620 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : ¬(CompactSpace (sp8)) :=
  propLogic68 _ _ _ fact338 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : ¬(ParacompactSpace (sp8)) :=
  propLogic68 _ _ _ fact331 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : T0Space (sp9) :=
  propLogic123 _ _ _ _ _ fact341 Shared00.fact979 fact274 Shared00.fact976
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : T1Space (sp9) :=
  propLogic123 _ _ _ _ _ fact341 Shared00.fact979 fact273 Shared00.fact975
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : T2Space (sp9) :=
  propLogic123 _ _ _ _ _ fact341 Shared00.fact979 fact272 Shared00.fact967
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : T25Space (sp9) :=
  propLogic123 _ _ _ _ _ fact341 Shared00.fact979 fact282 Shared00.fact985
    («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : TopologyByExample.FunctionallyHausdorffSpace (sp9) :=
  propLogic121 _ _ _ _ _ fact341 Shared00.fact979 fact281 Shared00.fact977
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : RegularSpace (sp9) :=
  propLogic123 _ _ _ _ _ fact341 Shared00.fact979 fact287 Shared00.fact983
    («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic150 _ _ _ _ _ fact341 Shared00.fact979 fact290
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(NormalSpace (sp9)) :=
  propLogic124 _ _ _ _ _ fact341 Shared00.fact979 fact293 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic150 _ _ _ _ _ fact341 Shared00.fact979 fact295
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic124 _ _ _ _ _ fact341 Shared00.fact979 fact297
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : PreconnectedSpace (sp9) :=
  propLogic121 _ _ _ _ _ fact341 Shared00.fact979 fact320 Shared00.fact971
    («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : TopologyByExample.PathPreconnectedSpace (sp9) :=
  propLogic123 _ _ _ _ _ fact341 Shared00.fact979 fact491 Shared00.fact968
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : TopologyByExample.ArcConnectedSpace (sp9) :=
  propLogic121 _ _ _ _ _ fact341 Shared00.fact979 fact494 Shared00.fact969
    («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : LocallyConnectedSpace (sp9) :=
  propLogic123 _ _ _ _ _ fact341 Shared00.fact979 fact306 Shared00.fact982
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : LocallyPathConnectedSpace (sp9) :=
  propLogic123 _ _ _ _ _ fact341 Shared00.fact979 fact305 Shared00.fact980
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : TopologyByExample.LocallyArcConnectedSpace (sp9) :=
  propLogic123 _ _ _ _ _ fact341 Shared00.fact979 fact327 Shared00.fact981
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic38 _ _ _ fact327 fact315 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) :=
  propLogic1 _ _ fact640 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

private theorem condition642 : Nontrivial TopologyByExample.RealsContinuumPower := by
  have h1271 : Nontrivial TopologyByExample.RealsContinuumPower := inferInstance
  exact h1271

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  have _h1272 : Nontrivial TopologyByExample.RealsContinuumPower := condition642
  propLogic69 _ _ _ _ _ _ fact341 Shared00.fact979 fact320 Shared00.fact971 fact641
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic1 _ _ fact643 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ fact341 Shared00.fact979 fact378
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ fact341 Shared00.fact979 fact316
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ fact341 Shared00.fact979 fact321
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ fact341 Shared00.fact979 fact323
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic124 _ _ _ _ _ fact341 Shared00.fact979 fact325
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic124 _ _ _ _ _ fact341 Shared00.fact979 fact328 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(DiscreteTopology (sp9)) :=
  propLogic150 _ _ _ _ _ fact341 Shared00.fact979 fact315 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic124 _ _ _ _ _ fact341 Shared00.fact979 fact332 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic150 _ _ _ _ _ fact341 Shared00.fact979 fact334
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : ¬(TopologyByExample.CountablyMetacompactSpace (sp9)) :=
  propLogic122 _ _ _ _ _ fact341 Shared00.fact979 Shared00.fact972
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(CompactSpace (sp9)) :=
  propLogic150 _ _ _ _ _ fact341 Shared00.fact979 fact338 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(ParacompactSpace (sp9)) :=
  propLogic124 _ _ _ _ _ fact341 Shared00.fact979 fact331 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : T2Space TopologyByExample.S1ClusterCT2NonUrysohnCM :=
    TopologyByExample.S1ClusterCT2NonUrysohnCM.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : T1Space TopologyByExample.S1ClusterCT2NonUrysohnCM :=
  propLogic3 _ _ fact657 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

private theorem condition659 : Nonempty TopologyByExample.S1ClusterCT2NonUrysohnCM := by
  have h1304 : Nonempty TopologyByExample.S1ClusterCT2NonUrysohnCM := inferInstance
  exact h1304

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : TopologyByExample.HasClosedPoint
    TopologyByExample.S1ClusterCT2NonUrysohnCM :=
  have _h1305 : Nonempty TopologyByExample.S1ClusterCT2NonUrysohnCM := condition659
  propLogic3 _ _ fact658 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : T0Space TopologyByExample.S1ClusterCT2NonUrysohnCM :=
  propLogic3 _ _ fact658 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : T0Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact660 Shared03.fact248 fact661
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : T1Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact660 Shared03.fact230 fact658
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : T2Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact660 Shared03.fact226 fact657
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(T25Space TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
    TopologyByExample.S1ClusterCT2NonUrysohnCM.not_t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(T25Space (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact665 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic0 _ _ fact665 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic71 _ _ _ _ _ Shared03.fact253 fact660 fact667
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(RegularSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic12 _ _ _ fact661 fact665 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(RegularSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact669 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(CompletelyRegularSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic38 _ _ _ fact661 fact667 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic71 _ _ _ _ _ Shared03.fact253 fact660 fact671
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM :=
    TopologyByExample.S1ClusterCT2NonUrysohnCM.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : TopologyByExample.HasDispersionPoint
    TopologyByExample.S1ClusterCT2NonUrysohnCM :=
    TopologyByExample.S1ClusterCT2NonUrysohnCM.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : TopologyByExample.BiconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM :=
  propLogic3 _ _ fact674 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(Subsingleton TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
    TopologyByExample.S1ClusterCT2NonUrysohnCM.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(CompactSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic188 _ _ _ _ fact657 fact675 fact676 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic10 _ _ _ fact674 fact677 (fun _ _ ↦
    «conditional_rule.ultraconnected-dispersion-implies-compact» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : ¬(NormalSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic8 _ _ _ fact673 fact678 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(NormalSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact679 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(CompletelyNormalSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic0 _ _ fact679 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(CompletelyNormalSpace (sp18)) :=
  propLogic71 _ _ _ _ _ Shared03.fact253 fact660 fact681
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(PerfectlyNormalSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic1 _ _ fact681 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact683 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : PreconnectedSpace TopologyByExample.S1ClusterCT2NonUrysohnCM :=
  propLogic3 _ _ fact673 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : PreconnectedSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared03.fact253 fact660 Shared03.fact225 fact685
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic12 _ _ _ fact675 fact676 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic7 _ _ _ fact657 fact687 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(TopologyByExample.PathPreconnectedSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact688 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(TopologyByExample.ArcConnectedSpace (sp18)) :=
  propLogic71 _ _ _ _ _ Shared03.fact253 fact660 fact687 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

private theorem fact691 : ¬(PreirreducibleSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic38 _ _ _ fact657 fact676 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(LocallyConnectedSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic143 _ _ _ _ fact658 fact675 fact691 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : ¬(LocallyConnectedSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact692
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : ¬(LocallyPathConnectedSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic1 _ _ fact692 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact694
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(DiscreteTopology TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic66 _ _ _ fact685 fact676 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic9 _ _ _ fact675 fact696 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact697
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

private theorem condition699 : Nontrivial TopologyByExample.S1ClusterCT2NonUrysohnCM := by
  have h1375 : Nontrivial TopologyByExample.S1ClusterCT2NonUrysohnCM :=
    TopologyByExample.S1ClusterCT2NonUrysohnCM.nontrivial
  exact h1375

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  have _h1376 : Nontrivial TopologyByExample.S1ClusterCT2NonUrysohnCM := condition699
  propLogic69 _ _ _ _ _ _ Shared03.fact253 fact660 Shared03.fact225 fact685 Shared03.fact254
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact700 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : TopologyByExample.StronglyConnectedSpace (sp18) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact660 Shared03.fact224 fact673
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact660 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(TotallyDisconnectedSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic9 _ _ _ fact685 fact676 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact704
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(TotallySeparatedSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic0 _ _ fact665 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact706
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(ZeroDimensionalSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic48 _ _ _ fact661 fact706 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact708 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic8 _ _ _ fact658 fact704 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact710 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(DiscreteTopology (sp18)) :=
  propLogic71 _ _ _ _ _ Shared03.fact253 fact660 fact696 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

private theorem fact713 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic1 _ _ fact667 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic0 _ _ fact713 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact714 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic0 _ _ fact714 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic71 _ _ _ _ _ Shared03.fact253 fact660 fact716
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(TopologyByExample.CountablyMetacompactSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact660 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(CompactSpace (sp18)) :=
  propLogic71 _ _ _ _ _ Shared03.fact253 fact660 fact677 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : ¬(ParacompactSpace TopologyByExample.S1ClusterCT2NonUrysohnCM) :=
  propLogic39 _ _ _ fact657 fact679 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : ¬(ParacompactSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact660 fact720 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition722 : Nonempty (WithTopology Bool ⊤) := by
  have h1423 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h1423
  have h1422 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h1423
    exact (inferInstance))
  exact h1422

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : ¬(T0Space (sp54)) :=
  have _h1421 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1424 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : ¬(T1Space (sp54)) :=
  have _h1427 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1428 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : ¬(T2Space (sp54)) :=
  have _h1431 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1432 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : ¬(T25Space (sp54)) :=
  have _h1435 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1436 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  have _h1439 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1440 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact13 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : RegularSpace (sp54) :=
  propLogic5 _ _ _ fact8 Shared03.fact704 (fun _ _ ↦ «conditional_rule.product-regular.forward» (X
    := (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(CompletelyRegularSpace (sp54)) :=
  have _h1445 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1446 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact14 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(NormalSpace (sp54)) :=
  have _h1449 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact17 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : ¬(CompletelyNormalSpace (sp54)) :=
  have _h1452 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact19 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : ¬(PerfectlyNormalSpace (sp54)) :=
  have _h1455 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact23 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : PreconnectedSpace (sp54) :=
  propLogic5 _ _ _ fact25 Shared03.fact615 (fun _ _ ↦ «conditional_rule.product-connected.forward»
    (X := (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(TopologyByExample.PathPreconnectedSpace (sp54)) :=
  have _h1460 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1461 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact29 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact734 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : ¬(LocallyConnectedSpace (sp54)) :=
  have _h1466 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1467 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact34 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(LocallyPathConnectedSpace (sp54)) :=
  have _h1470 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1471 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact36 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact737 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic167 _ _ _ fact12 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic1 _ _ fact739 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : TopologyByExample.StronglyConnectedSpace (sp54) :=
  propLogic5 _ _ _ fact11 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  have _h1482 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1483 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : ¬(TotallyDisconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic9 _ _ _ fact25 fact12 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : ¬(TotallyDisconnectedSpace (sp54)) :=
  have _h1488 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1489 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact743 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : ¬(TotallySeparatedSpace TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic1 _ _ fact13 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : ¬(TotallySeparatedSpace (sp54)) :=
  have _h1494 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1495 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact745 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(ZeroDimensionalSpace TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic1 _ _ fact14 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : ¬(ZeroDimensionalSpace (sp54)) :=
  have _h1500 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1501 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact747 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic8 _ _ _ fact0 fact743 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  have _h1506 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1507 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact749 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(DiscreteTopology TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic66 _ _ _ fact25 fact12 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : ¬(DiscreteTopology (sp54)) :=
  have _h1512 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact751 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  have _h1515 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1516 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact263 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  have _h1519 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1520 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact270 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(TopologyByExample.CountablyMetacompactSpace (sp54)) :=
  have _h1523 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact21 («conditional_rule.product-countably-metacompact-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(CompactSpace (sp54)) :=
  have _h1526 : Nonempty TopologyByExample.CorkscrewDispersionTreeRudin := condition1
  have _h1527 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact54 («conditional_rule.product-compact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(ParacompactSpace (sp54)) :=
  have _h1530 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact56 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : T0Space (sp38) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact2 Shared01.fact1003 fact10
    («conditional_rule.wedge-t0» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(T1Space (sp38)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact2 Shared01.fact1004 («conditional_rule.wedge-t1» (X
    := (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(T2Space (sp38)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact2 Shared01.fact1005 («conditional_rule.wedge-t2» (X
    := (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(T25Space (sp38)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact2 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2 fact13
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(RegularSpace (sp38)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact2 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(CompletelyRegularSpace (sp38)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2 fact14
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(NormalSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact17 («conditional_rule.wedge-normal» (X :=
    (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(CompletelyNormalSpace (sp38)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2 fact19 («conditional_rule.wedge-completely-normal»
    (X := (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact23 («conditional_rule.wedge-perfectly-normal»
    (X := (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : PreconnectedSpace (sp38) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact2 Shared01.fact1020 fact25
    («conditional_rule.wedge-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact29 («conditional_rule.wedge-path-connected» (X
    := (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2 fact32 («conditional_rule.wedge-arc-connected» (X
    := (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(LocallyConnectedSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact34 («conditional_rule.wedge-locally-connected»
    (X := (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact36
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) :=
  propLogic9 _ _ _ fact31 fact751 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact773
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : TopologyByExample.HasDispersionPoint (sp38) :=
  propLogic201 _ _ _ _ _ _ _ Shared01.fact1029 fact2 Shared01.fact1038 fact0 Shared01.fact1022
    fact27 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : TopologyByExample.BiconnectedSpace (sp38) :=
  propLogic3 _ _ fact775 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : TopologyByExample.StronglyConnectedSpace (sp38) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact2 Shared01.fact1034 fact11
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp38)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact2 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(TotallyDisconnectedSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact743
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact745
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact747 («conditional_rule.wedge-zero-dimensional»
    (X := (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact749 («conditional_rule.wedge-scattered» (X :=
    (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : ¬(DiscreteTopology (sp38)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2 fact751 («conditional_rule.wedge-discrete» (X :=
    (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact263 («conditional_rule.wedge-metrizable» (X :=
    (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2 fact270
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : ¬(TopologyByExample.CountablyMetacompactSpace (sp38)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2 fact21
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : ¬(CompactSpace (sp38)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2 fact54 («conditional_rule.wedge-compact» (X :=
    (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : ¬(ParacompactSpace (sp38)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2 fact56 («conditional_rule.wedge-paracompact» (X :=
    (Prop)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

private theorem fact789 : TopologyByExample.HasClosedPoint
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
  have _h1596 : Nonempty TopologyByExample.S1ClusterCUrysohnNonRegNonCM := condition198
  propLogic3 _ _ fact163 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : T0Space (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact122 fact164
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : T1Space (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact110 fact163
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : T2Space (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact108 fact162
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : T25Space (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact133 fact161
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 fact789 fact171
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : ¬(RegularSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact789 fact173 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 fact789 fact175
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(NormalSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact789 fact182 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 fact789 fact184
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact789 fact186
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : PreconnectedSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
  propLogic3 _ _ fact169 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : PreconnectedSpace (sp13) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact113 fact800
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(TopologyByExample.PathPreconnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(LocallyConnectedSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact789 fact193
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

private theorem condition807 : Nontrivial TopologyByExample.S1ClusterCUrysohnNonRegNonCM := by
  have h1632 : Nontrivial TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM.nontrivial
  exact h1632

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  have _h1633 : Nontrivial TopologyByExample.S1ClusterCUrysohnNonRegNonCM := condition807
  propLogic69 _ _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact113 fact800 Shared02.fact124
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic1 _ _ fact808 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(TopologyByExample.StronglyConnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM :=
  propLogic41 _ _ _ fact192 fact162 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : TopologyByExample.TotallyPathDisconnectedSpace (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact93 fact811
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(DiscreteTopology (sp13)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact789 fact204 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : ¬(TopologyByExample.CountablyMetacompactSpace (sp13)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 fact789 fact178
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : ¬(CompactSpace (sp13)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact789 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : ¬(ParacompactSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact789 fact216 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace :=
    TopologyByExample.DeletedCorkscrewBernsteinSpace.totallyPathDisconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : T1Space TopologyByExample.DeletedCorkscrewBernsteinSpace :=
  propLogic3 _ _ fact823 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : T0Space TopologyByExample.DeletedCorkscrewBernsteinSpace :=
  propLogic3 _ _ fact824 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : T0Space (sp37) :=
  propLogic138 _ _ _ fact825 Shared02.fact1077 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : T1Space (sp37) :=
  propLogic138 _ _ _ fact824 Shared02.fact1069 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace :=
    TopologyByExample.DeletedCorkscrewBernsteinSpace.functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : T25Space TopologyByExample.DeletedCorkscrewBernsteinSpace :=
  propLogic4 _ _ fact828 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : T2Space TopologyByExample.DeletedCorkscrewBernsteinSpace :=
  propLogic3 _ _ fact829 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : T2Space (sp37) :=
  propLogic138 _ _ _ fact830 Shared02.fact1059 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : T25Space (sp37) :=
  propLogic138 _ _ _ fact829 Shared02.fact1095 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : TopologyByExample.FunctionallyHausdorffSpace (sp37) :=
  propLogic138 _ _ _ fact828 Shared02.fact1078 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : RegularSpace TopologyByExample.DeletedCorkscrewBernsteinSpace :=
    TopologyByExample.DeletedCorkscrewBernsteinSpace.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : RegularSpace (sp37) :=
  propLogic138 _ _ _ fact834 Shared02.fact1089 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(CompletelyRegularSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
    TopologyByExample.DeletedCorkscrewBernsteinSpace.not_completelyRegularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic100 _ _ _ fact836 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

private theorem fact838 : R0Space TopologyByExample.DeletedCorkscrewBernsteinSpace :=
  propLogic3 _ _ fact834 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(NormalSpace TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic39 _ _ _ fact838 fact836 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(NormalSpace (sp37)) :=
  propLogic100 _ _ _ fact839 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : ¬(CompletelyNormalSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic0 _ _ fact839 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic100 _ _ _ fact841 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(PerfectlyNormalSpace TopologyByExample.DeletedCorkscrewBernsteinSpace)
    :=
  propLogic1 _ _ fact841 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic100 _ _ _ fact843 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition845 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := by
  have h1700 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := inferInstance
  exact h1700

private theorem condition846 : Nonempty TopologyByExample.RudinBernsteinSpace := by
  have h1702 : Nonempty TopologyByExample.RudinBernsteinSpace := inferInstance
  exact h1702

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(PreconnectedSpace (sp37)) :=
  have _h1701 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  have _h1703 : Nonempty TopologyByExample.RudinBernsteinSpace := condition846
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  have _h1706 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  have _h1707 : Nonempty TopologyByExample.RudinBernsteinSpace := condition846
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic0 _ _ fact848 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : LocallyConnectedSpace TopologyByExample.DeletedCorkscrewBernsteinSpace
    := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : LocallyConnectedSpace (sp37) :=
  propLogic138 _ _ _ fact850 Shared02.fact1086 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic27 _ _ _ fact834 fact836 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(DiscreteTopology TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic0 _ _ fact852 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(LocallyPathConnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic7 _ _ _ fact823 fact853 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic100 _ _ _ fact854 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic0 _ _ fact854 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic100 _ _ _ fact856 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic0 _ _ fact847 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic8 _ _ _ fact851 fact848 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  have _h1730 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  have _h1731 : Nonempty TopologyByExample.RudinBernsteinSpace := condition846
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : TopologyByExample.TotallyPathDisconnectedSpace (sp37) :=
  propLogic138 _ _ _ fact823 Shared02.fact1083 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : PreconnectedSpace TopologyByExample.DeletedCorkscrewBernsteinSpace :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(TotallyDisconnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic9 _ _ _ fact862 fact853 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic100 _ _ _ fact863 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : ¬(TotallySeparatedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic1 _ _ fact863 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic100 _ _ _ fact865 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(ZeroDimensionalSpace TopologyByExample.DeletedCorkscrewBernsteinSpace)
    :=
  propLogic1 _ _ fact836 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic100 _ _ _ fact867 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic8 _ _ _ fact824 fact863 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic100 _ _ _ fact869 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(DiscreteTopology (sp37)) :=
  propLogic100 _ _ _ fact853 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : ¬(ParacompactSpace TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic39 _ _ _ fact830 fact839 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic0 _ _ fact872 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic100 _ _ _ fact873 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic197 _ _ _ _ fact850 fact823 fact853 (fun _ _ _ ↦
    «conditional_rule.discrete-of-locally-connected-completely-metrizable-totally-path-disconnected»
    (X := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic100 _ _ _ fact875 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(TopologyByExample.CountablyMetacompactSpace (sp37)) :=
  propLogic97 _ _ _ Shared02.fact1060 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(CompactSpace TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic0 _ _ fact852 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(CompactSpace (sp37)) :=
  propLogic100 _ _ _ fact878 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(ParacompactSpace (sp37)) :=
  propLogic100 _ _ _ fact872 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : TopologyByExample.HasClosedPoint
    TopologyByExample.DeletedCorkscrewBernsteinSpace :=
  have _h1773 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic3 _ _ fact824 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : T0Space (sp14) :=
  propLogic72 _ _ _ _ _ fact881 Shared02.fact1080 fact825 Shared02.fact1077
    («conditional_rule.wedge-t0» (X := (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : T1Space (sp14) :=
  propLogic72 _ _ _ _ _ fact881 Shared02.fact1080 fact824 Shared02.fact1069
    («conditional_rule.wedge-t1» (X := (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : T2Space (sp14) :=
  propLogic72 _ _ _ _ _ fact881 Shared02.fact1080 fact830 Shared02.fact1059
    («conditional_rule.wedge-t2» (X := (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : T25Space (sp14) :=
  propLogic72 _ _ _ _ _ fact881 Shared02.fact1080 fact829 Shared02.fact1095
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : TopologyByExample.FunctionallyHausdorffSpace (sp14) :=
  propLogic70 _ _ _ _ _ fact881 Shared02.fact1080 fact828 Shared02.fact1078
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : RegularSpace (sp14) :=
  propLogic72 _ _ _ _ _ fact881 Shared02.fact1080 fact834 Shared02.fact1089
    («conditional_rule.wedge-regular» (X := (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic114 _ _ _ _ _ fact881 Shared02.fact1080 fact836
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : ¬(NormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact839 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic114 _ _ _ _ _ fact881 Shared02.fact1080 fact841
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact843
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : PreconnectedSpace (sp14) :=
  propLogic70 _ _ _ _ _ fact881 Shared02.fact1080 fact862 Shared02.fact1072
    («conditional_rule.wedge-connected» (X := (TopologyByExample.DeletedCorkscrewBernsteinSpace))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

private theorem fact893 : ¬(Subsingleton TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic1 _ _ fact853 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic2 _ _ _ fact823 fact893 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : ¬(TopologyByExample.PathPreconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact894 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic0 _ _ fact894 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic114 _ _ _ _ _ fact881 Shared02.fact1080 fact896 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : LocallyConnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ fact881 Shared02.fact1080 fact850 Shared02.fact1086
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact854
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact856
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic8 _ _ _ fact850 fact854 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem condition902 : Nontrivial TopologyByExample.RudinBernsteinSpace := by
  have h1815 : Nontrivial TopologyByExample.RudinBernsteinSpace := inferInstance
  exact h1815

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  have _h1816 : Nontrivial TopologyByExample.RudinBernsteinSpace := condition902
  propLogic69 _ _ _ _ _ _ fact881 Shared02.fact1080 fact862 Shared02.fact1072 fact901
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic1 _ _ fact903 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic66 _ _ _ fact828 fact893 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact905
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : TopologyByExample.TotallyPathDisconnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ fact881 Shared02.fact1080 fact823 Shared02.fact1083
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact863
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact865
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact867
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact869 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : ¬(DiscreteTopology (sp14)) :=
  propLogic114 _ _ _ _ _ fact881 Shared02.fact1080 fact853 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact873 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic114 _ _ _ _ _ fact881 Shared02.fact1080 fact875
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(TopologyByExample.CountablyMetacompactSpace (sp14)) :=
  propLogic71 _ _ _ _ _ fact881 Shared02.fact1080 Shared02.fact1060
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(CompactSpace (sp14)) :=
  propLogic114 _ _ _ _ _ fact881 Shared02.fact1080 fact878 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(ParacompactSpace (sp14)) :=
  propLogic73 _ _ _ _ _ fact881 Shared02.fact1080 fact872 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : T0Space (sp17) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact789 Shared00.fact570 fact164
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : T1Space (sp17) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact789 Shared00.fact551 fact163
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : T2Space (sp17) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact789 Shared00.fact548 fact162
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : T25Space (sp17) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact789 Shared00.fact573 fact161
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact789 fact171
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(RegularSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact173 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact789 fact175
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : ¬(NormalSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact182 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact789 fact184
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact186 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : PreconnectedSpace (sp17) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 fact789 Shared00.fact554 fact800
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic12 _ _ _ fact192 fact170 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic7 _ _ _ fact162 fact929 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : ¬(TopologyByExample.PathPreconnectedSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact930 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact789 fact929 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(LocallyConnectedSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact193
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact195
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(DiscreteTopology TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic0 _ _ fact204 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic9 _ _ _ fact192 fact935 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact936
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : TopologyByExample.HasDispersionPoint (sp17) :=
  propLogic210 _ _ _ _ _ _ _ Shared00.fact561 fact789 Shared00.fact551 fact163 Shared00.fact535
    fact191 («conditional_rule.wedge-dispersion-t1-t1» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : TopologyByExample.BiconnectedSpace (sp17) :=
  propLogic3 _ _ fact938 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact789 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : TopologyByExample.TotallyPathDisconnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact789 Shared00.fact550 fact811
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : ¬(TotallyDisconnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic9 _ _ _ fact800 fact170 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact942
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(TotallySeparatedSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic1 _ _ fact171 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact944
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(ZeroDimensionalSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic1 _ _ fact175 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact946 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) :=
  propLogic8 _ _ _ fact163 fact942 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact948 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : ¬(DiscreteTopology (sp17)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact789 fact935 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact204 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact789 fact211
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(TopologyByExample.CountablyMetacompactSpace (sp17)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact789 fact178
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(CompactSpace (sp17)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact789 fact214 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(ParacompactSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact789 fact216 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : T0Space (sp16) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact2 Shared00.fact570 fact10
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : T1Space (sp16) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact2 Shared00.fact551 fact0 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : T2Space (sp16) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact2 Shared00.fact548 fact253
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : T25Space (sp16) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact2 Shared00.fact573 fact252
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact2 fact13
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : RegularSpace (sp16) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact2 Shared00.fact566 fact8
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact2 fact14 («conditional_rule.wedge-completely-regular»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : ¬(NormalSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact17 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact2 fact19 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact23 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : PreconnectedSpace (sp16) :=
  propLogic109 _ _ _ _ _ Shared00.fact561 fact2 Shared00.fact554 fact25
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(TopologyByExample.PathPreconnectedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact29 («conditional_rule.wedge-path-connected» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact2 fact32 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : ¬(LocallyConnectedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact34 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact36
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact773
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : TopologyByExample.HasDispersionPoint (sp16) :=
  propLogic211 _ _ _ _ _ _ _ Shared00.fact561 fact2 Shared00.fact551 fact0 Shared00.fact535 fact27
    («conditional_rule.wedge-dispersion-t1-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : TopologyByExample.BiconnectedSpace (sp16) :=
  propLogic3 _ _ fact972 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  propLogic149 _ _ _ _ _ Shared00.fact561 fact2 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : TopologyByExample.TotallyPathDisconnectedSpace (sp16) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact2 Shared00.fact550 fact28
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact743
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact745 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact747 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact749 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : ¬(DiscreteTopology (sp16)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact2 fact751 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact263 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact2 fact270
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(TopologyByExample.CountablyMetacompactSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact2 fact21
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : ¬(CompactSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact2 fact54 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(ParacompactSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact2 fact56 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : T0Space (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 fact2 Shared02.fact839 fact10
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : T1Space (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 fact2 Shared02.fact799 fact0 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : T2Space (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 fact2 Shared02.fact798 fact253
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(T25Space (sp25)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 fact2 Shared01.fact483 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 fact2 fact13
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(RegularSpace (sp25)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 fact2 Shared02.fact807 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 fact2 fact14 («conditional_rule.wedge-completely-regular»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(NormalSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact17 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 fact2 fact19 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact23 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : PreconnectedSpace (sp25) :=
  propLogic109 _ _ _ _ _ Shared01.fact485 fact2 Shared02.fact820 fact25
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact29 («conditional_rule.wedge-path-connected» (X
    := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 fact2 fact32 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : ¬(LocallyConnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact34 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact36
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact773
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

private theorem condition1002 : Nontrivial TopologyByExample.CorkscrewDispersionTreeRudin := by
  have h2015 : Nontrivial TopologyByExample.CorkscrewDispersionTreeRudin := inferInstance
  exact h2015

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  have _h2016 : Nontrivial TopologyByExample.CorkscrewDispersionTreeRudin := condition1002
  propLogic110 _ _ _ _ _ _ Shared01.fact485 fact2 Shared02.fact820 fact25 Shared01.fact486
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic1 _ _ fact1003 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : TopologyByExample.StronglyConnectedSpace (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 fact2 Shared01.fact494 fact11
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : TopologyByExample.TotallyPathDisconnectedSpace (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 fact2 Shared02.fact800 fact28
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact743
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact745 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact747 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact749 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(DiscreteTopology (sp25)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 fact2 fact751 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact263 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 fact2 fact270
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(TopologyByExample.CountablyMetacompactSpace (sp25)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 fact2 fact21
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(CompactSpace (sp25)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 fact2 fact54 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : ¬(ParacompactSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 fact2 fact56 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : T0Space (sp11) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact2 Shared02.fact330 fact10
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : T1Space (sp11) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact2 Shared02.fact329 fact0 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : T2Space (sp11) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact2 Shared02.fact356 fact253
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : T25Space (sp11) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact2 Shared02.fact355 fact252
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact2 fact13
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : RegularSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact2 Shared02.fact328 fact8
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact2 fact14 («conditional_rule.wedge-completely-regular»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(NormalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact17 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(CompletelyNormalSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact2 fact19 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact23 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : PreconnectedSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared02.fact346 fact2 Shared02.fact337 fact25
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(TopologyByExample.PathPreconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact29 («conditional_rule.wedge-path-connected» (X
    := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact2 fact32 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(LocallyConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact34 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact36
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact773
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  have _h2077 : Nontrivial TopologyByExample.CorkscrewDispersionTreeRudin := condition1002
  propLogic110 _ _ _ _ _ _ Shared02.fact346 fact2 Shared02.fact337 fact25 Shared02.fact347
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact1033 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : TopologyByExample.StronglyConnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact2 Shared02.fact331 fact11
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : TopologyByExample.TotallyPathDisconnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact2 Shared02.fact324 fact28
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact743
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact745 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact747 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact749 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(DiscreteTopology (sp11)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact2 fact751 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact263 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact2 fact270
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(TopologyByExample.CountablyMetacompactSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact2 fact21
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(CompactSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact2 fact54 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(ParacompactSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact2 fact56 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : T0Space (sp15) :=
  propLogic113 _ _ _ _ _ Shared03.fact108 fact2 Shared03.fact118 fact10
    («conditional_rule.wedge-t0» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : T1Space (sp15) :=
  propLogic113 _ _ _ _ _ Shared03.fact108 fact2 Shared03.fact106 fact0 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(T2Space (sp15)) :=
  propLogic149 _ _ _ _ _ Shared03.fact108 fact2 Shared03.fact94 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(T25Space (sp15)) :=
  propLogic149 _ _ _ _ _ Shared03.fact108 fact2 Shared03.fact121 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared03.fact108 fact2 fact13
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(RegularSpace (sp15)) :=
  propLogic149 _ _ _ _ _ Shared03.fact108 fact2 Shared03.fact117 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared03.fact108 fact2 fact14 («conditional_rule.wedge-completely-regular»
    (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(NormalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact17 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared03.fact108 fact2 fact19 («conditional_rule.wedge-completely-normal»
    (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact23 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard03
