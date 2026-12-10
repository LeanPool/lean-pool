/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Prelude
public import LeanPool.TopologyByExample.Slices.Sparse
import LeanPool.TopologyByExample.Axioms.TowerNumber
import LeanPool.TopologyByExample.Operators.ClosedExtension
import LeanPool.TopologyByExample.Operators.CountablePower
import LeanPool.TopologyByExample.Operators.OnePoint
import LeanPool.TopologyByExample.Operators.OpenExtension
import LeanPool.TopologyByExample.Operators.PointwiseFunctionSpace
import LeanPool.TopologyByExample.Operators.Product
import LeanPool.TopologyByExample.Operators.ProductTransfers
import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Basic
import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Rat
import LeanPool.TopologyByExample.Operators.Sum
import LeanPool.TopologyByExample.Spaces.CWCompactLandmarks
import LeanPool.TopologyByExample.Spaces.CWManifoldLandmarks
import LeanPool.TopologyByExample.Spaces.CompactHausdorffBatch6ZfcEdF
import LeanPool.TopologyByExample.Theorems.AlexandrovSpaces
import LeanPool.TopologyByExample.Theorems.ArcConnectedExamples
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.ArcExampleCoverage
import LeanPool.TopologyByExample.Theorems.ArcJoining
import LeanPool.TopologyByExample.Theorems.ArcObstructions
import LeanPool.TopologyByExample.Theorems.ArcScattered
import LeanPool.TopologyByExample.Theorems.ArcTransfers
import LeanPool.TopologyByExample.Theorems.AuxiliaryStudyTheorems
import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
import LeanPool.TopologyByExample.Theorems.BiconnectedSmallNormal
import LeanPool.TopologyByExample.Theorems.BiconnectedStrong
import LeanPool.TopologyByExample.Theorems.BiconnectedT0
import LeanPool.TopologyByExample.Theorems.BoundedClosedHausdorff
import LeanPool.TopologyByExample.Theorems.CWCompact1D
import LeanPool.TopologyByExample.Theorems.CWCompactTheorems
import LeanPool.TopologyByExample.Theorems.CWComplexExclusions
public import LeanPool.TopologyByExample.Theorems.CWComplexProperties
public import LeanPool.TopologyByExample.Theorems.CantorBendixsonRank
import LeanPool.TopologyByExample.Theorems.CardinalityBounds
import LeanPool.TopologyByExample.Theorems.Category
import LeanPool.TopologyByExample.Theorems.CauchySequenceCompletion
import LeanPool.TopologyByExample.Theorems.CccSigmaLocallyFiniteBase
import LeanPool.TopologyByExample.Theorems.ChainFullNormality
import LeanPool.TopologyByExample.Theorems.ChartCardinality
import LeanPool.TopologyByExample.Theorems.ClosedDiscreteContinuum
import LeanPool.TopologyByExample.Theorems.ClosedSetMetricCollapse
import LeanPool.TopologyByExample.Theorems.CocountableTopology
import LeanPool.TopologyByExample.Theorems.CofiniteTopology
import LeanPool.TopologyByExample.Theorems.CoherentOpenUnion
import LeanPool.TopologyByExample.Theorems.CollectionwiseNormal
import LeanPool.TopologyByExample.Theorems.CompactBiconnectedAndIndiscreteTransfers
import LeanPool.TopologyByExample.Theorems.CompactBiconnectedObstructions
import LeanPool.TopologyByExample.Theorems.CompactHausdorffBatch4ZfcTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffClasses
import LeanPool.TopologyByExample.Theorems.CompactHausdorffClassicalTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffCore
import LeanPool.TopologyByExample.Theorems.CompactHausdorffDyadicTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffExistingHarvest
import LeanPool.TopologyByExample.Theorems.CompactHausdorffHereditarilyParacompactTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffParacompactOrderTheorems
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
import LeanPool.TopologyByExample.Theorems.CompactHausdorffRadialCorsonTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffTransfers
import LeanPool.TopologyByExample.Theorems.CompactPathlessCone
import LeanPool.TopologyByExample.Theorems.CompactScatteredAndT1Biconnected
import LeanPool.TopologyByExample.Theorems.Compactness
import LeanPool.TopologyByExample.Theorems.CompactnessVariants
import LeanPool.TopologyByExample.Theorems.CompleteLocallyConnected
import LeanPool.TopologyByExample.Theorems.CompletelyNormalConnectedScattered
import LeanPool.TopologyByExample.Theorems.ConnectedCardinality
public import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.CountableDispersionSet
import LeanPool.TopologyByExample.Theorems.CountableExtent
import LeanPool.TopologyByExample.Theorems.CountableT1Metacompact
import LeanPool.TopologyByExample.Theorems.CountablyCompactFullNormality
import LeanPool.TopologyByExample.Theorems.CountablyCompactRegular
import LeanPool.TopologyByExample.Theorems.DenseFilterExpansion
import LeanPool.TopologyByExample.Theorems.DiamondScatteredQuotient
import LeanPool.TopologyByExample.Theorems.Disconnectedness
import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtension
import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtensionTopology
import LeanPool.TopologyByExample.Theorems.DiscreteNaturalsPower
import LeanPool.TopologyByExample.Theorems.DispersionCriteria
import LeanPool.TopologyByExample.Theorems.DispersionLocallyConnectedObstructions
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
import LeanPool.TopologyByExample.Theorems.DispersionT0
import LeanPool.TopologyByExample.Theorems.DomainTheoryCore
import LeanPool.TopologyByExample.Theorems.DomainTheoryFrontierTheorems
import LeanPool.TopologyByExample.Theorems.DomainTheoryLandmarks
import LeanPool.TopologyByExample.Theorems.DomainTheoryOperatorTransfers
public import LeanPool.TopologyByExample.Theorems.DomainTheoryProperties
import LeanPool.TopologyByExample.Theorems.DoubleJones
import LeanPool.TopologyByExample.Theorems.Dowker
import LeanPool.TopologyByExample.Theorems.DowkerAlephTwo.Ordinals
import LeanPool.TopologyByExample.Theorems.DowkerAlephTwo.Topology
import LeanPool.TopologyByExample.Theorems.EngelkingIntegration
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.FilterAttachment
import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormalCountableParacompact
import LeanPool.TopologyByExample.Theorems.FullNormalSeparable
public import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HereditarilyConnectedDispersion
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupBoost
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupCore
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
import LeanPool.TopologyByExample.Theorems.HyperconnectedMetacompact
import LeanPool.TopologyByExample.Theorems.IndependentLinkedMatrix
import LeanPool.TopologyByExample.Theorems.Indiscrete
import LeanPool.TopologyByExample.Theorems.IntervalGaps
import LeanPool.TopologyByExample.Theorems.KappaDowker.Basic
import LeanPool.TopologyByExample.Theorems.KappaDowker.Cardinals
import LeanPool.TopologyByExample.Theorems.KappaDowker.Normal
import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
import LeanPool.TopologyByExample.Theorems.LinkedFilterRecursion
import LeanPool.TopologyByExample.Theorems.LocalArcBasics
import LeanPool.TopologyByExample.Theorems.LocalArcCardinality
import LeanPool.TopologyByExample.Theorems.LocallyConnectedZeroDimensional
import LeanPool.TopologyByExample.Theorems.LowerSetTopology
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.MetricSigmaBasis
import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Basic
import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Omega1Top
import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Setup
import LeanPool.TopologyByExample.Theorems.Morita.BingH
import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.BingSpace
import LeanPool.TopologyByExample.Theorems.Morita.MichaelType
import LeanPool.TopologyByExample.Theorems.NagataSmirnov
import LeanPool.TopologyByExample.Theorems.NormalArcObstruction
import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
import LeanPool.TopologyByExample.Theorems.NormalParacompactScattered
import LeanPool.TopologyByExample.Theorems.NotT1BiconnectedNoDispersion
import LeanPool.TopologyByExample.Theorems.OmegaBounded
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.OpenProblemTheorems
import LeanPool.TopologyByExample.Theorems.OrderSeqCompact
import LeanPool.TopologyByExample.Theorems.OrderTopology
public import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.ParacompactScattered
import LeanPool.TopologyByExample.Theorems.Paracompactness
import LeanPool.TopologyByExample.Theorems.PathDispersion
import LeanPool.TopologyByExample.Theorems.PathDispersionUltraconnected
import LeanPool.TopologyByExample.Theorems.PathToArc
import LeanPool.TopologyByExample.Theorems.PerfectlyNormalSigmaBasis
import LeanPool.TopologyByExample.Theorems.PolishBiconnectedDispersion
import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
import LeanPool.TopologyByExample.Theorems.PolishSpacesCompactDim
import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
import LeanPool.TopologyByExample.Theorems.PolishSpacesDimDecomp
import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples
import LeanPool.TopologyByExample.Theorems.PolishSpacesExclusionsV3
import LeanPool.TopologyByExample.Theorems.PolishSpacesGlue
import LeanPool.TopologyByExample.Theorems.PolishSpacesOrderDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties
import LeanPool.TopologyByExample.Theorems.PolishSpacesSmallStrata
import LeanPool.TopologyByExample.Theorems.PolishSpacesZeroDimChar
import LeanPool.TopologyByExample.Theorems.PortAdjunction
import LeanPool.TopologyByExample.Theorems.ProdLex
import LeanPool.TopologyByExample.Theorems.PrueferPart01
import LeanPool.TopologyByExample.Theorems.PseudocompactCovers
import LeanPool.TopologyByExample.Theorems.RayExtensions
public import LeanPool.TopologyByExample.Theorems.Realcompact
import LeanPool.TopologyByExample.Theorems.RegularSigmaBasis
import LeanPool.TopologyByExample.Theorems.ScatteredMetricGDelta
import LeanPool.TopologyByExample.Theorems.ScatteredObstructions
import LeanPool.TopologyByExample.Theorems.ScatteredStudyObstructions
import LeanPool.TopologyByExample.Theorems.ScatteredZeroDimensional
import LeanPool.TopologyByExample.Theorems.Separation
import LeanPool.TopologyByExample.Theorems.SeparationQuotient
import LeanPool.TopologyByExample.Theorems.SeparationVariants
import LeanPool.TopologyByExample.Theorems.SeqCompactProduct
import LeanPool.TopologyByExample.Theorems.SequentialInverseLimit
import LeanPool.TopologyByExample.Theorems.SigmaCompactMetacompact
import LeanPool.TopologyByExample.Theorems.SigmaCompactZeroDimensional
import LeanPool.TopologyByExample.Theorems.SigmaDiscreteBase
public import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteBase
import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteNormal
import LeanPool.TopologyByExample.Theorems.SingularHomologyMayerVietoris
import LeanPool.TopologyByExample.Theorems.SlitCompletion
public import LeanPool.TopologyByExample.Theorems.SmallClasses
import LeanPool.TopologyByExample.Theorems.SpaceProperties.NatProdOpcHomeo
import LeanPool.TopologyByExample.Theorems.StationaryGraphTail
import LeanPool.TopologyByExample.Theorems.StationaryGraphTopology
import LeanPool.TopologyByExample.Theorems.StationaryOrdinal
import LeanPool.TopologyByExample.Theorems.StoneCechConstruction
import LeanPool.TopologyByExample.Theorems.StoneCechZeroSetConstruction
import LeanPool.TopologyByExample.Theorems.StoneFiniteCode
public import LeanPool.TopologyByExample.Theorems.Submetrizable
import LeanPool.TopologyByExample.Theorems.SuslinCarrier
import LeanPool.TopologyByExample.Theorems.T0BiconnectedNoDispersionObstructions
import LeanPool.TopologyByExample.Theorems.T1BiconnectedTPD
import LeanPool.TopologyByExample.Theorems.TriageBatch2Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch3Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch4Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch5Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch6Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch7Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch9Theorems
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedBiconnected
import LeanPool.TopologyByExample.Theorems.UltraconnectedDispersion
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
import LeanPool.TopologyByExample.Theorems.UniformCone
public import LeanPool.TopologyByExample.Theorems.UniqueSequentialLimits
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets

/-!
# Shared Boolean theory for generated studies

Generated from the canonical implications and conditions by `tools/gen_study_bundles.py`.
Each study retains its own candidate certificate and explicit ambient hypotheses.

The generator was written by Codex (OpenAI's AI model) and Claude (Anthropic's AI model)
working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/
open TopologyByExample.Slices TopologyByExample.Slices.Sparse
public section
namespace TopologyByExample.Generated.StudyTheory
universe u
open Set Filter Topology Cardinal
-- Coordinate 0: abelian-fundamental-group
-- Coordinate 1: abelian-homeomorphism-group
-- Coordinate 2: acyclic
-- Coordinate 3: admits-topological-group-structure
-- Coordinate 4: alexandrov
-- Coordinate 5: almost-discrete
-- Coordinate 6: anticompact
-- Coordinate 7: arc-connected
-- Coordinate 8: aspherical
-- Coordinate 9: b-space
-- Coordinate 10: baire
-- Coordinate 11: biconnected
-- Coordinate 12: bihomogeneous
-- Coordinate 13: c-space
-- Coordinate 14: cardinality-at-most-2-to-c
-- Coordinate 15: cardinality-at-most-c
-- Coordinate 16: cardinality-c
-- Coordinate 17: cardinality-less-than-c
-- Coordinate 18: closed-discrete-continuum
-- Coordinate 19: coherent
-- Coordinate 20: compact-open-basis
-- Coordinate 21: compact-open-homeo-group
-- Coordinate 22: compact
-- Coordinate 23: complete-linearly-orderable
-- Coordinate 24: completely-metrizable
-- Coordinate 25: completely-normal
-- Coordinate 26: completely-regular
-- Coordinate 27: connected
-- Coordinate 28: contains-beta-nat
-- Coordinate 29: contractible
-- Coordinate 30: core-compact
-- Coordinate 31: corson-compact
-- Coordinate 32: countable-chain-condition
-- Coordinate 33: countable-dense-homogeneous
-- Coordinate 34: countable-dimensional
-- Coordinate 35: countable-extent
-- Coordinate 36: countable-homeomorphism-group
-- Coordinate 37: countable-tightness
-- Coordinate 38: countable
-- Coordinate 39: countably-compact
-- Coordinate 40: countably-metacompact
-- Coordinate 41: countably-paracompact
-- Coordinate 42: cw-complex
-- Coordinate 43: d-space
-- Coordinate 44: dim-at-most-one
-- Coordinate 45: discrete
-- Coordinate 46: dyadic
-- Coordinate 47: eberlein-compact
-- Coordinate 48: embeddable-in-real-line
-- Coordinate 49: euler-characteristic-zero
-- Coordinate 50: extremally-disconnected
-- Coordinate 51: f-space
-- Coordinate 52: finite-cantor-bendixson-rank
-- Coordinate 53: finite-dimensional
-- Coordinate 54: finite-fundamental-group
-- Coordinate 55: finite-homeomorphism-group
-- Coordinate 56: finite
-- Coordinate 57: finitely-generated-fundamental-group
-- Coordinate 58: finitely-generated-homology
-- Coordinate 59: finitely-many-orbits
-- Coordinate 60: first-countable
-- Coordinate 61: fixed-point-property
-- Coordinate 62: frechet-urysohn
-- Coordinate 63: fully-normal
-- Coordinate 64: fully-t4
-- Coordinate 65: functionally-hausdorff
-- Coordinate 66: h-space
-- Coordinate 67: has-closed-point
-- Coordinate 68: has-countable-dispersion-set
-- Coordinate 69: has-dispersion-point
-- Coordinate 70: has-isolated-point
-- Coordinate 71: has-nontrivial-convergent-sequence
-- Coordinate 72: hereditarily-connected
-- Coordinate 73: hereditarily-lindelof
-- Coordinate 74: hereditarily-paracompact
-- Coordinate 75: hereditarily-separable
-- Coordinate 76: homeomorphism-fixed-point-property
-- Coordinate 77: homogeneous
-- Coordinate 78: hyperconnected
-- Coordinate 79: indiscrete
-- Coordinate 80: kc-space
-- Coordinate 81: limit-point-compact
-- Coordinate 82: lindelof
-- Coordinate 83: linearly-orderable
-- Coordinate 84: locally-arc-connected
-- Coordinate 85: locally-compact
-- Coordinate 86: locally-connected
-- Coordinate 87: locally-path-connected
-- Coordinate 88: locally-relatively-compact
-- Coordinate 89: metacompact
-- Coordinate 90: metrizable
-- Coordinate 91: noetherian
-- Coordinate 92: normal
-- Coordinate 93: nowhere-locally-compact
-- Coordinate 94: omega-bounded
-- Coordinate 95: open-orbits
-- Coordinate 96: p-space
-- Coordinate 97: paracompact
-- Coordinate 98: path-connected
-- Coordinate 99: perfectly-normal
-- Coordinate 100: pseudocompact
-- Coordinate 101: punctiform
-- Coordinate 102: r0
-- Coordinate 103: radial
-- Coordinate 104: rationally-acyclic
-- Coordinate 105: realcompact
-- Coordinate 106: regular
-- Coordinate 107: rigid
-- Coordinate 108: scattered
-- Coordinate 109: scott
-- Coordinate 110: second-category
-- Coordinate 111: second-countable
-- Coordinate 112: semiregular
-- Coordinate 113: separable
-- Coordinate 114: sequential
-- Coordinate 115: sequentially-compact
-- Coordinate 116: sequentially-discrete
-- Coordinate 117: sigma-compact
-- Coordinate 118: sigma-locally-compact
-- Coordinate 119: sigma-locally-finite-base
-- Coordinate 120: simply-connected
-- Coordinate 121: sober
-- Coordinate 122: strongly-2-homogeneous
-- Coordinate 123: strongly-connected
-- Coordinate 124: strongly-locally-homogeneous
-- Coordinate 125: submetrizable
-- Coordinate 126: subsingleton
-- Coordinate 127: t-d
-- Coordinate 128: t0
-- Coordinate 129: t1
-- Coordinate 130: t2
-- Coordinate 131: torsion-free-fundamental-group
-- Coordinate 132: torsion-free-homology
-- Coordinate 133: torsion-homeomorphism-group
-- Coordinate 134: totally-disconnected
-- Coordinate 135: totally-path-disconnected
-- Coordinate 136: totally-separated
-- Coordinate 137: trivial-first-homology
-- Coordinate 138: ultraconnected
-- Coordinate 139: unique-sequential-limits
-- Coordinate 140: uniquely-homogeneous
-- Coordinate 141: urysohn
-- Coordinate 142: weakly-infinite-dimensional
-- Coordinate 143: weakly-locally-compact
-- Coordinate 144: weight-at-most-c
-- Coordinate 145: well-filtered
-- Coordinate 146: zero-dimensional
-- Coordinate 147: ?nonempty
-- Coordinate 148: ?nontrivial
@[expose] section
/-- The topological proposition represented by each coordinate of the full Boolean theory. -/
def proposition (X : Type u) [TopologicalSpace X] (i : Fin 149) : Prop := (if i.val < 74 then (if
    i.val < 37 then (if i.val < 18 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then
    (if i.val < 1 then (TopologyByExample.AbelianFundamentalGroupSpace X) else
    (TopologyByExample.AbelianHomeomorphismGroup X)) else (if i.val < 3 then
    (TopologyByExample.AcyclicSpace X) else (TopologyByExample.AdmitsTopologicalGroupStructure X)))
    else (if i.val < 6 then (if i.val < 5 then (AlexandrovDiscrete X) else
    (TopologyByExample.AlmostDiscreteSpace X)) else (if i.val < 7 then
    (TopologyByExample.AnticompactSpace X) else (if i.val < 8 then
    (TopologyByExample.ArcConnectedSpace X) else (TopologyByExample.AsphericalSpace X))))) else (if
    i.val < 13 then (if i.val < 11 then (if i.val < 10 then (TopologyByExample.BSpace X) else
    (BaireSpace X)) else (if i.val < 12 then (TopologyByExample.BiconnectedSpace X) else
    (TopologyByExample.BihomogeneousSpace X))) else (if i.val < 15 then (if i.val < 14 then
    (TopologyByExample.CSpace X) else (Cardinal.mk X ≤ 2 ^ Cardinal.continuum)) else (if i.val < 16
    then (Cardinal.mk X ≤ Cardinal.continuum) else (if i.val < 17 then (Cardinal.mk X =
    Cardinal.continuum) else (Cardinal.mk X < Cardinal.continuum)))))) else (if i.val < 27 then (if
    i.val < 22 then (if i.val < 20 then (if i.val < 19 then (∃ s : Set X, IsClosed s ∧ IsDiscrete s
    ∧ Cardinal.continuum ≤ Cardinal.mk s) else (TopologyByExample.CoherentSpace X)) else (if i.val
    < 21 then (PrespectralSpace X) else (TopologyByExample.CompactOpenHomeoGroup X))) else (if
    i.val < 24 then (if i.val < 23 then (CompactSpace X) else (∃ o : CompleteLinearOrder X, letI :=
    o; OrderTopology X)) else (if i.val < 25 then (TopologicalSpace.IsCompletelyMetrizableSpace X)
    else (if i.val < 26 then (CompletelyNormalSpace X) else (CompletelyRegularSpace X))))) else (if
    i.val < 32 then (if i.val < 29 then (if i.val < 28 then (PreconnectedSpace X) else
    (TopologyByExample.ContainsBetaNat X)) else (if i.val < 30 then (ContractibleSpace X) else (if
    i.val < 31 then (TopologyByExample.CoreCompactSpace X) else
    (TopologyByExample.CorsonCompactSpace X)))) else (if i.val < 34 then (if i.val < 33 then (∀ S :
    Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) else
    (TopologyByExample.CountableDenseHomogeneousSpace X)) else (if i.val < 35 then
    (TopologyByExample.CountableDimensionalSpace X) else (if i.val < 36 then (∀ s : Set X, ¬
    s.Countable → ∃ x, AccPt x (𝓟 s)) else (TopologyByExample.CountableHomeomorphismGroup X)))))))
    else (if i.val < 55 then (if i.val < 46 then (if i.val < 41 then (if i.val < 39 then (if i.val
    < 38 then (TopologyByExample.CountablyTightSpace X) else (Countable X)) else (if i.val < 40
    then (CountablyCompactSpace X) else (TopologyByExample.CountablyMetacompactSpace X))) else (if
    i.val < 43 then (if i.val < 42 then (TopologyByExample.CountablyParacompactSpace X) else
    (TopologyByExample.CWComplexSpace X)) else (if i.val < 44 then (TopologyByExample.DSpace X)
    else (if i.val < 45 then (TopologyByExample.DimAtMostOneSpace X) else (DiscreteTopology X)))))
    else (if i.val < 50 then (if i.val < 48 then (if i.val < 47 then (TopologyByExample.DyadicSpace
    X) else (TopologyByExample.EberleinCompactSpace X)) else (if i.val < 49 then
    (TopologyByExample.EmbeddableInRealLine X) else (TopologyByExample.EulerCharacteristicZeroSpace
    X))) else (if i.val < 52 then (if i.val < 51 then (ExtremallyDisconnected X) else
    (TopologyByExample.FSpace X)) else (if i.val < 53 then
    (TopologyByExample.FiniteCantorBendixsonRankSpace X) else (if i.val < 54 then
    (TopologyByExample.FiniteDimensionalSpace X) else
    (TopologyByExample.FiniteFundamentalGroupSpace X)))))) else (if i.val < 64 then (if i.val < 59
    then (if i.val < 57 then (if i.val < 56 then (TopologyByExample.FiniteHomeomorphismGroup X)
    else (Finite X)) else (if i.val < 58 then
    (TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X) else
    (TopologyByExample.FinitelyGeneratedHomologySpace X))) else (if i.val < 61 then (if i.val < 60
    then (TopologyByExample.FinitelyManyOrbitsSpace X) else (FirstCountableTopology X)) else (if
    i.val < 62 then (TopologyByExample.FixedPointProperty X) else (if i.val < 63 then
    (FrechetUrysohnSpace X) else (TopologyByExample.FullyT4Space X ∧ T1Space X))))) else (if i.val
    < 69 then (if i.val < 66 then (if i.val < 65 then (TopologyByExample.FullyT4Space X) else
    (TopologyByExample.FunctionallyHausdorffSpace X)) else (if i.val < 67 then
    (TopologyByExample.AdmitsHSpaceStructure X) else (if i.val < 68 then
    (TopologyByExample.HasClosedPoint X) else (TopologyByExample.HasCountableDispersionSet X))))
    else (if i.val < 71 then (if i.val < 70 then (TopologyByExample.HasDispersionPoint X) else
    (TopologyByExample.HasIsolatedPoint X)) else (if i.val < 72 then
    (TopologyByExample.HasNontrivialConvergentSequence X) else (if i.val < 73 then
    (TopologyByExample.HereditarilyConnectedSpace X) else (HereditarilyLindelofSpace X)))))))) else
    (if i.val < 111 then (if i.val < 92 then (if i.val < 83 then (if i.val < 78 then (if i.val < 76
    then (if i.val < 75 then (TopologyByExample.HereditarilyParacompactSpace X) else
    (TopologyByExample.HereditarilySeparableSpace X)) else (if i.val < 77 then
    (TopologyByExample.HomeomorphismFixedPointProperty X) else (TopologyByExample.HomogeneousSpace
    X))) else (if i.val < 80 then (if i.val < 79 then (PreirreducibleSpace X) else
    (IndiscreteTopology X)) else (if i.val < 81 then (TopologyByExample.KCSpace X) else (if i.val <
    82 then (∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s)) else (LindelofSpace X))))) else (if
    i.val < 87 then (if i.val < 85 then (if i.val < 84 then (∃ o : LinearOrder X, @OrderTopology X
    _ o.toPreorder) else (TopologyByExample.LocallyArcConnectedSpace X)) else (if i.val < 86 then
    (LocallyCompactSpace X) else (LocallyConnectedSpace X))) else (if i.val < 89 then (if i.val <
    88 then (LocallyPathConnectedSpace X) else (TopologyByExample.LocallyRelativelyCompactSpace X))
    else (if i.val < 90 then (TopologyByExample.MetacompactSpace X) else (if i.val < 91 then
    (TopologicalSpace.MetrizableSpace X) else (TopologicalSpace.NoetherianSpace X)))))) else (if
    i.val < 101 then (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then (NormalSpace X)
    else (TopologyByExample.NowhereLocallyCompactSpace X)) else (if i.val < 95 then (∀ s : Set X,
    s.Countable → IsCompact (closure s)) else (TopologyByExample.OpenOrbitsSpace X))) else (if
    i.val < 98 then (if i.val < 97 then (TopologyByExample.PSpace X) else (ParacompactSpace X))
    else (if i.val < 99 then (TopologyByExample.PathPreconnectedSpace X) else (if i.val < 100 then
    (PerfectlyNormalSpace X) else (TopologyByExample.PseudocompactSpace X))))) else (if i.val < 106
    then (if i.val < 103 then (if i.val < 102 then (TopologyByExample.PunctiformSpace X) else
    (R0Space X)) else (if i.val < 104 then (TopologyByExample.RadialSpace X) else (if i.val < 105
    then (TopologyByExample.RationallyAcyclicSpace X) else (TopologyByExample.RealcompactSpace
    X)))) else (if i.val < 108 then (if i.val < 107 then (RegularSpace X) else
    (TopologyByExample.RigidSpace X)) else (if i.val < 109 then (TopologyByExample.ScatteredSpace
    X) else (if i.val < 110 then (TopologyByExample.ScottTopologySpace X) else (¬ IsMeagre
    (Set.univ : Set X)))))))) else (if i.val < 130 then (if i.val < 120 then (if i.val < 115 then
    (if i.val < 113 then (if i.val < 112 then (SecondCountableTopology X) else
    (TopologyByExample.SemiregularSpace X)) else (if i.val < 114 then
    (TopologicalSpace.SeparableSpace X) else (SequentialSpace X))) else (if i.val < 117 then (if
    i.val < 116 then (SeqCompactSpace X) else (TopologyByExample.SequentiallyDiscreteSpace X)) else
    (if i.val < 118 then (SigmaCompactSpace X) else (if i.val < 119 then (SigmaCompactSpace X ∧
    WeaklyLocallyCompactSpace X) else (TopologyByExample.SigmaLocallyFiniteBase X))))) else (if
    i.val < 125 then (if i.val < 122 then (if i.val < 121 then (SimplyConnectedSpace X) else
    (TopologyByExample.SoberSpace X)) else (if i.val < 123 then
    (TopologyByExample.StronglyTwoHomogeneousSpace X) else (if i.val < 124 then
    (TopologyByExample.StronglyConnectedSpace X) else
    (TopologyByExample.StronglyLocallyHomogeneousSpace X)))) else (if i.val < 127 then (if i.val <
    126 then (TopologyByExample.SubmetrizableSpace X) else (Subsingleton X)) else (if i.val < 128
    then (TopologyByExample.TDSpace X) else (if i.val < 129 then (T0Space X) else (T1Space X))))))
    else (if i.val < 139 then (if i.val < 134 then (if i.val < 132 then (if i.val < 131 then
    (T2Space X) else (TopologyByExample.TorsionFreeFundamentalGroupSpace X)) else (if i.val < 133
    then (TopologyByExample.TorsionFreeHomologySpace X) else
    (TopologyByExample.TorsionHomeomorphismGroup X))) else (if i.val < 136 then (if i.val < 135
    then (TotallyDisconnectedSpace X) else (TopologyByExample.TotallyPathDisconnectedSpace X)) else
    (if i.val < 137 then (TotallySeparatedSpace X) else (if i.val < 138 then
    (TopologyByExample.TrivialFirstHomologySpace X) else (TopologyByExample.UltraconnectedSpace
    X))))) else (if i.val < 144 then (if i.val < 141 then (if i.val < 140 then
    (TopologyByExample.UniqueSequentialLimitsSpace X) else
    (TopologyByExample.UniquelyHomogeneousSpace X)) else (if i.val < 142 then (T25Space X) else (if
    i.val < 143 then (TopologyByExample.WeaklyInfiniteDimensionalSpace X) else
    (WeaklyLocallyCompactSpace X)))) else (if i.val < 146 then (if i.val < 145 then
    (TopologyByExample.WeightAtMostContinuum X) else (TopologyByExample.WellFilteredSpace X)) else
    (if i.val < 147 then (ZeroDimensionalSpace X) else (if i.val < 148 then (Nonempty X) else
    (Nontrivial X)))))))))
/-- The truth values of the full Boolean theory on a topological space. -/
noncomputable def topologyRow (X : Type u) [TopologicalSpace X] : Row 149 := fun i ↦ @decide
    (proposition X i) (Classical.propDecidable _)
end
-- Retain the uniform rule signature, including topology instances for cardinality rules.

end TopologyByExample.Generated.StudyTheory
