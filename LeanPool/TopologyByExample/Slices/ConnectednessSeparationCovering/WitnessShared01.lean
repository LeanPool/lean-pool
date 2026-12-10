/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Prelude
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessCore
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
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CWManifoldLandmarks
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterRudinBouquet
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.Sierpinski
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.UnitInterval
import LeanPool.TopologyByExample.Theorems.AlexandrovSpaces
public import LeanPool.TopologyByExample.Theorems.ArcConnectedExamples
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.ArcExampleCoverage
import LeanPool.TopologyByExample.Theorems.ArcTransfers
import LeanPool.TopologyByExample.Theorems.BoundedClosedHausdorff
public import LeanPool.TopologyByExample.Theorems.CWComplexProperties
import LeanPool.TopologyByExample.Theorems.CauchySequenceCompletion
import LeanPool.TopologyByExample.Theorems.ClosedSetMetricCollapse
import LeanPool.TopologyByExample.Theorems.CocountableTopology
import LeanPool.TopologyByExample.Theorems.CofiniteTopology
import LeanPool.TopologyByExample.Theorems.CoherentOpenUnion
import LeanPool.TopologyByExample.Theorems.CollectionwiseNormal
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffExamples
public import LeanPool.TopologyByExample.Theorems.CompactParacompactProfiles
import LeanPool.TopologyByExample.Theorems.CompactPathlessCone
import LeanPool.TopologyByExample.Theorems.CompactnessVariants
import LeanPool.TopologyByExample.Theorems.ComplementTopologyDispersion
public import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.ConvexLocalArcs
public import LeanPool.TopologyByExample.Theorems.CountableDispersionSet
import LeanPool.TopologyByExample.Theorems.DenseFilterExpansion
import LeanPool.TopologyByExample.Theorems.DiamondScatteredQuotient
import LeanPool.TopologyByExample.Theorems.Disconnectedness
import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtension
import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtensionTopology
import LeanPool.TopologyByExample.Theorems.DiscreteNaturalsPower
public import LeanPool.TopologyByExample.Theorems.DispersionExamples
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
import LeanPool.TopologyByExample.Theorems.DomainTheoryOperatorTransfers
import LeanPool.TopologyByExample.Theorems.DomainTheoryProperties
import LeanPool.TopologyByExample.Theorems.DoubleJones
import LeanPool.TopologyByExample.Theorems.Dowker
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.FilterAttachment
public import LeanPool.TopologyByExample.Theorems.FinalTopologyArcs
import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupExamples
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
import LeanPool.TopologyByExample.Theorems.IndependentLinkedMatrix
import LeanPool.TopologyByExample.Theorems.Indiscrete
public import LeanPool.TopologyByExample.Theorems.IndiscreteFactorArcs
import LeanPool.TopologyByExample.Theorems.IntervalGaps
import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
import LeanPool.TopologyByExample.Theorems.LinkedFilterRecursion
public import LeanPool.TopologyByExample.Theorems.LongOrderArcs
import LeanPool.TopologyByExample.Theorems.LowerSetTopology
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
public import LeanPool.TopologyByExample.Theorems.OverlappingIntervalArcs
import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.PathlessCone
import LeanPool.TopologyByExample.Theorems.PolishBiconnectedDispersion
public import LeanPool.TopologyByExample.Theorems.PolishSpacesAtlasV3
import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties
import LeanPool.TopologyByExample.Theorems.PortAdjunction
import LeanPool.TopologyByExample.Theorems.ProdLex
import LeanPool.TopologyByExample.Theorems.PrueferPart01
public import LeanPool.TopologyByExample.Theorems.RadialCountablyMetacompact
import LeanPool.TopologyByExample.Theorems.RayExtensions
public import LeanPool.TopologyByExample.Theorems.Realcompact
public import LeanPool.TopologyByExample.Theorems.RightOrderTopologies
public import LeanPool.TopologyByExample.Theorems.RightRayArcs
import LeanPool.TopologyByExample.Theorems.Separation
import LeanPool.TopologyByExample.Theorems.SeparationQuotient
import LeanPool.TopologyByExample.Theorems.SeparationVariants
import LeanPool.TopologyByExample.Theorems.SeqCompactProduct
import LeanPool.TopologyByExample.Theorems.SequentialInverseLimit
import LeanPool.TopologyByExample.Theorems.SigmaDiscreteBase
import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteBase
public import LeanPool.TopologyByExample.Theorems.SineCurveArcs
import LeanPool.TopologyByExample.Theorems.SingularHomologyMayerVietoris
import LeanPool.TopologyByExample.Theorems.SlitCompletion
public import LeanPool.TopologyByExample.Theorems.SmallClasses
public import LeanPool.TopologyByExample.Theorems.SpecializingArcEndpoints
public import LeanPool.TopologyByExample.Theorems.SquareConeArcs
import LeanPool.TopologyByExample.Theorems.StationaryGraphTail
import LeanPool.TopologyByExample.Theorems.StationaryGraphTopology
import LeanPool.TopologyByExample.Theorems.StationaryOrdinal
import LeanPool.TopologyByExample.Theorems.StoneCechConstruction
import LeanPool.TopologyByExample.Theorems.StoneCechZeroSetConstruction
import LeanPool.TopologyByExample.Theorems.StoneFiniteCode
public import LeanPool.TopologyByExample.Theorems.Submetrizable
import LeanPool.TopologyByExample.Theorems.SuslinCarrier
public import LeanPool.TopologyByExample.Theorems.TriageBatch8Theorems
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.UpperMetacompactness
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
/-!
Generated shared intermediate witness facts (shard 01).

The generator was written by Codex (OpenAI's AI model), Gemini (Google's AI model) and
Claude (Anthropic's AI model) working under the direction of David R. MacIver, who reviews it
and is responsible for it.
-/
open Set Filter Topology Cardinal
@[expose] public section
namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shared01
open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core
theorem fact0 : TopologyByExample.ArcConnectedSpace TopologyByExample.AlexandroffSquare :=
    TopologyByExample.AlexandroffSquare.arcConnectedSpace
theorem fact1 : CompactSpace TopologyByExample.AlexandroffSquare :=
    TopologyByExample.AlexandroffSquare.compactSpace
theorem fact2 : ¬(FirstCountableTopology TopologyByExample.AlexandroffSquare) :=
    TopologyByExample.AlexandroffSquare.not_firstCountableTopology
theorem fact3 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.AlexandroffSquare) :=
  propLogic1 _ _ fact2 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact4 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.AlexandroffSquare) :=
  propLogic0 _ _ fact3 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact5 : ¬(CompletelyNormalSpace TopologyByExample.AlexandroffSquare) :=
    TopologyByExample.AlexandroffSquare.not_completelyNormalSpace
theorem fact6 : T2Space TopologyByExample.AlexandroffSquare :=
    TopologyByExample.AlexandroffSquare.t2Space
theorem fact7 : TopologyByExample.RealcompactSpace TopologyByExample.AlexandroffSquare :=
  propLogic6 _ _ _ fact1 fact6 (fun _ _ ↦ «conditional_rule.compact-hausdorff-implies-realcompact»
    (X := (TopologyByExample.AlexandroffSquare)))
theorem fact8 : CompletelyRegularSpace TopologyByExample.AlexandroffSquare :=
  propLogic3 _ _ fact7 (fun _ ↦ «conditional_rule.realcompact-implies-completely-regular» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact9 : TopologyByExample.PathPreconnectedSpace TopologyByExample.AlexandroffSquare :=
  propLogic4 _ _ fact0 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact10 : PreconnectedSpace TopologyByExample.AlexandroffSquare :=
  propLogic3 _ _ fact9 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact11 : CountablyCompactSpace TopologyByExample.AlexandroffSquare :=
  propLogic4 _ _ fact1 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact12 : TopologyByExample.CountablyParacompactSpace TopologyByExample.AlexandroffSquare :=
  propLogic4 _ _ fact11 (fun _ ↦ «conditional_rule.countably-compact-implies-countably-paracompact»
    (X := (TopologyByExample.AlexandroffSquare)))
theorem fact13 : TopologyByExample.CountablyMetacompactSpace TopologyByExample.AlexandroffSquare :=
  propLogic3 _ _ fact12 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact14 : ¬(LocallyConnectedSpace TopologyByExample.AlexandroffSquare) :=
    TopologyByExample.AlexandroffSquare.not_locallyConnectedSpace
theorem fact15 : ¬(DiscreteTopology TopologyByExample.AlexandroffSquare) :=
  propLogic0 _ _ fact14 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact16 : T1Space TopologyByExample.AlexandroffSquare :=
  propLogic3 _ _ fact6 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem condition17 : Nonempty TopologyByExample.AlexandroffSquare := by
  have h24 : Nonempty TopologyByExample.AlexandroffSquare := inferInstance
  exact h24
theorem fact18 : TopologyByExample.HasClosedPoint TopologyByExample.AlexandroffSquare :=
  have _h25 : Nonempty TopologyByExample.AlexandroffSquare := condition17
  propLogic3 _ _ fact16 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact19 : ¬(PerfectlyNormalSpace TopologyByExample.AlexandroffSquare) :=
  propLogic1 _ _ fact5 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact20 : ¬(IndiscreteTopology TopologyByExample.AlexandroffSquare) :=
  propLogic0 _ _ fact19 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact21 : ¬(LocallyPathConnectedSpace TopologyByExample.AlexandroffSquare) :=
  propLogic1 _ _ fact14 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact22 : ¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.AlexandroffSquare)
    :=
  propLogic0 _ _ fact21 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact23 : NormalSpace TopologyByExample.AlexandroffSquare :=
  propLogic6 _ _ _ fact1 fact6 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact24 : ParacompactSpace TopologyByExample.AlexandroffSquare :=
  propLogic4 _ _ fact1 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact25 : R0Space TopologyByExample.AlexandroffSquare :=
  propLogic3 _ _ fact16 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact26 : ¬(Subsingleton TopologyByExample.AlexandroffSquare) :=
  propLogic1 _ _ fact15 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact27 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.AlexandroffSquare) :=
  propLogic11 _ _ _ fact0 fact26 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact28 : ¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.AlexandroffSquare) :=
  propLogic48 _ _ _ fact8 fact20 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact29 : T0Space TopologyByExample.AlexandroffSquare :=
  propLogic3 _ _ fact16 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact30 : ¬(TotallyDisconnectedSpace TopologyByExample.AlexandroffSquare) :=
  propLogic9 _ _ _ fact10 fact15 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact31 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.AlexandroffSquare) :=
  propLogic48 _ _ _ fact9 fact26 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact32 : ¬(TotallySeparatedSpace TopologyByExample.AlexandroffSquare) :=
  propLogic1 _ _ fact30 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.AlexandroffSquare)))
theorem fact33 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.AlexandroffSquare) :=
  propLogic10 _ _ _ fact25 fact20 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem fact34 : ¬(ZeroDimensionalSpace TopologyByExample.AlexandroffSquare) :=
  propLogic9 _ _ _ fact10 fact20 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.AlexandroffSquare)))
theorem condition35 : Nonempty ℝ := by
  have h60 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h60
theorem fact36 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  have _h61 : Nonempty ℝ := condition35
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X := (ℝ)))
theorem fact37 : ¬(CompactSpace ℝ) := TopologyByExample.RealLine.not_compactSpace
theorem fact38 : ¬(CompactSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic23 _ _ fact37 («conditional_rule.closed-extension-compact» (X := (ℝ)))
theorem fact39 : ¬(T2Space (TopologyByExample.ClosedExtension (ℝ))) :=
  have _h68 : Nonempty ℝ := condition35
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (ℝ)))
theorem fact40 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic0 _ _ fact39 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact41 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (ℝ))) :=
  propLogic0 _ _ fact40 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact42 : PreirreducibleSpace (TopologyByExample.ClosedExtension (ℝ)) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := (ℝ)))
theorem fact43 : TopologyByExample.CWComplexSpace ℝ :=
    TopologyByExample.CWManifolds.realLine_cwComplexSpace
theorem fact44 : T2Space ℝ :=
  propLogic4 _ _ fact43 (fun _ ↦ «conditional_rule.cw-complex-implies-t2» (X := (ℝ)))
theorem fact45 : ¬(TopologyByExample.FixedPointProperty ℝ) :=
    TopologyByExample.PolishSpaces.realLine_not_fixedPointProperty
theorem fact46 : ¬(Subsingleton ℝ) :=
  have _h81 : Nonempty ℝ := condition35
  propLogic1 _ _ fact45 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-fixed-point-property» (X := (ℝ)))
theorem fact47 : ¬(PreirreducibleSpace ℝ) :=
  propLogic38 _ _ _ fact44 fact46 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X := (ℝ)))
theorem fact48 : ¬(TopologyByExample.HereditarilyConnectedSpace ℝ) :=
  propLogic0 _ _ fact47 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (ℝ)))
theorem fact49 : ¬(TopologyByExample.HereditarilyConnectedSpace (TopologyByExample.ClosedExtension
    (ℝ))) :=
  propLogic23 _ _ fact48 («conditional_rule.closed-extension-hereditarily-connected» (X := (ℝ)))
theorem fact50 : ¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic2 _ _ _ fact42 fact49 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact51 : ¬(RegularSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  have _h89 : Nonempty ℝ := condition35
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := (ℝ)))
theorem fact52 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic0 _ _ fact51 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact53 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedExtension (ℝ)) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X := (ℝ)))
theorem fact54 : PreconnectedSpace (TopologyByExample.ClosedExtension (ℝ)) :=
  propLogic3 _ _ fact53 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact55 : TopologyByExample.RealcompactSpace ℝ := inferInstance
theorem fact56 : ¬(TopologyByExample.PseudocompactSpace ℝ) :=
  propLogic7 _ _ _ fact55 fact37 (fun _ _ ↦
    «conditional_rule.realcompact-pseudocompact-implies-compact» (X := (ℝ)))
theorem fact57 : ¬(CountablyCompactSpace ℝ) :=
  propLogic0 _ _ fact56 (fun _ ↦ «conditional_rule.countably-compact-implies-pseudocompact» (X :=
    (ℝ)))
theorem fact58 : ¬(CountablyCompactSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic23 _ _ fact57 («conditional_rule.closed-extension-countably-compact» (X := (ℝ)))
theorem fact59 : TopologyByExample.HasIsolatedPoint (TopologyByExample.ClosedExtension (ℝ)) :=
  propLogic25 _ («conditional_rule.closed-extension-isolated-point» (X := (ℝ)))
theorem fact60 : ¬ IsMeagre (Set.univ : Set (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic4 _ _ fact59 (fun _ ↦ «conditional_rule.isolated-point-implies-second-category» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact61 : ¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedExtension
    (ℝ))) :=
  propLogic75 _ _ _ _ fact60 fact42 fact58 (fun h1 _ _ ↦
    «conditional_rule.nonmeagre-hyperconnected-countably-metacompact-implies-countably-compact» (X
    := (TopologyByExample.ClosedExtension (ℝ))) (h1 := h1))
theorem fact62 : ¬(TopologyByExample.CountablyParacompactSpace (TopologyByExample.ClosedExtension
    (ℝ))) :=
  propLogic39 _ _ _ fact42 fact58 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact63 : ¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  have _h112 : Nonempty ℝ := condition35
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X := (ℝ)))
theorem fact64 : ¬(DiscreteTopology (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic0 _ _ fact63 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact65 : ¬(T25Space (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic1 _ _ fact39 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact66 : ¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (ℝ))) :=
  propLogic0 _ _ fact65 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact67 : T1Space ℝ :=
  propLogic3 _ _ fact44 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (ℝ)))
theorem fact68 : TopologyByExample.HasClosedPoint ℝ :=
  have _h123 : Nonempty ℝ := condition35
  propLogic3 _ _ fact67 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X := (ℝ)))
theorem fact69 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedExtension (ℝ)) :=
  propLogic3 _ _ fact68 (fun _ ↦ «conditional_rule.closed-extension-has-closed-point» (X := (ℝ)))
theorem fact70 : ¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedExtension
    (ℝ))) :=
  have _h127 : Nonempty ℝ := condition35
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X := (ℝ)))
theorem fact71 : TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension (ℝ)) :=
  propLogic4 _ _ fact42 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact72 : ¬(TopologyByExample.StronglyConnectedSpace ℝ) :=
  propLogic1 _ _ fact56 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (ℝ)))
theorem fact73 : ¬(TopologyByExample.UltraconnectedSpace ℝ) :=
  propLogic1 _ _ fact72 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X :=
    (ℝ)))
theorem fact74 : ¬(TopologyByExample.UltraconnectedSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic23 _ _ fact73 («conditional_rule.closed-extension-ultraconnected» (X := (ℝ)))
theorem fact75 : ¬(NormalSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic8 _ _ _ fact71 fact74 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact76 : ¬(ParacompactSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic1 _ _ fact62 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact77 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  have _h142 : Nonempty ℝ := condition35
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := (ℝ)))
theorem fact78 : TopologyByExample.ArcConnectedSpace ℝ :=
    TopologyByExample.arcConnectedSpace_of_real_vector_space
theorem fact79 : ¬(TopologyByExample.ScatteredSpace ℝ) :=
  propLogic11 _ _ _ fact78 fact46 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (ℝ)))
theorem fact80 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic23 _ _ fact79 («conditional_rule.closed-extension-scattered» (X := (ℝ)))
theorem fact81 : T0Space ℝ :=
  propLogic3 _ _ fact67 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (ℝ)))
theorem fact82 : T0Space (TopologyByExample.ClosedExtension (ℝ)) :=
  propLogic26 _ _ fact81 («conditional_rule.closed-extension-t0» (X := (ℝ)))
theorem fact83 : ¬(T1Space (TopologyByExample.ClosedExtension (ℝ))) :=
  have _h153 : Nonempty ℝ := condition35
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (ℝ)))
theorem fact84 : ¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  have _h156 : Nonempty ℝ := condition35
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X := (ℝ)))
theorem fact85 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (ℝ))) :=
  propLogic1 _ _ fact83 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.ClosedExtension (ℝ))))
theorem fact86 : ¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension (ℝ))) :=
  have _h161 : Nonempty ℝ := condition35
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X := (ℝ)))
theorem fact87 : TopologyByExample.ArcConnectedSpace (CofiniteTopology ℝ) :=
  have h164 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  (by
    let X := ℝ
    let h_continuum := h164
    exact (TopologyByExample.ArcExampleCoverage.cofinite_arc h_continuum))
theorem fact88 : ¬(TopologyByExample.BiconnectedSpace (CofiniteTopology ℝ)) :=
  have h166 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  have h167 : Uncountable ℝ := (by
    let X := ℝ
    let h_continuum := h166
    exact (TopologyByExample.CofiniteTopology.uncountable_of_continuum_le h_continuum))
  let : Uncountable ℝ := h167
  have h168 : Infinite ℝ := (by
    let X := ℝ
    let h_continuum := h166
    let h_uncountable := h167
    exact (inferInstance))
  let : Infinite ℝ := h168
  (by
    let X := ℝ
    let h_continuum := h166
    let h_uncountable := h167
    let h_infinite := h168
    exact (TopologyByExample.CofiniteTopology.not_biconnected))
theorem fact89 : CompactSpace (CofiniteTopology ℝ) :=
  (by
    let X := ℝ
    exact (inferInstance))
theorem fact90 : ¬(T2Space (CofiniteTopology ℝ)) :=
  have h173 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  have h174 : Uncountable ℝ := (by
    let X := ℝ
    let h_continuum := h173
    exact (TopologyByExample.CofiniteTopology.uncountable_of_continuum_le h_continuum))
  let : Uncountable ℝ := h174
  have h175 : Infinite ℝ := (by
    let X := ℝ
    let h_continuum := h173
    let h_uncountable := h174
    exact (inferInstance))
  let : Infinite ℝ := h175
  (by
    let X := ℝ
    let h_continuum := h173
    let h_uncountable := h174
    let h_infinite := h175
    exact (TopologyByExample.CofiniteTopology.not_t2Space))
theorem fact91 : ¬(TopologicalSpace.MetrizableSpace (CofiniteTopology ℝ)) :=
  propLogic0 _ _ fact90 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (CofiniteTopology
    ℝ)))
theorem fact92 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (CofiniteTopology ℝ)) :=
  propLogic0 _ _ fact91 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (CofiniteTopology ℝ)))
theorem fact93 : PreirreducibleSpace (CofiniteTopology ℝ) :=
  have h182 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  have h183 : Uncountable ℝ := (by
    let X := ℝ
    let h_continuum := h182
    exact (TopologyByExample.CofiniteTopology.uncountable_of_continuum_le h_continuum))
  let : Uncountable ℝ := h183
  have h184 : Infinite ℝ := (by
    let X := ℝ
    let h_continuum := h182
    let h_uncountable := h183
    exact (inferInstance))
  let : Infinite ℝ := h184
  (by
    let X := ℝ
    let h_continuum := h182
    let h_uncountable := h183
    let h_infinite := h184
    exact (TopologyByExample.CofiniteTopology.preirreducibleSpace))
theorem fact94 : TopologyByExample.StronglyConnectedSpace (CofiniteTopology ℝ) :=
  propLogic4 _ _ fact93 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X :=
    (CofiniteTopology ℝ)))
theorem fact95 : T1Space (CofiniteTopology ℝ) :=
  (by
    let X := ℝ
    exact (inferInstance))
theorem fact96 : R0Space (CofiniteTopology ℝ) :=
  propLogic3 _ _ fact95 (fun _ ↦ «conditional_rule.t1-implies-r0» (X := (CofiniteTopology ℝ)))
theorem fact97 : ¬(FirstCountableTopology (CofiniteTopology ℝ)) :=
  have h193 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  have h194 : Uncountable ℝ := (by
    let X := ℝ
    let h_continuum := h193
    exact (TopologyByExample.CofiniteTopology.uncountable_of_continuum_le h_continuum))
  let : Uncountable ℝ := h194
  (by
    let X := ℝ
    let h_continuum := h193
    let h_uncountable := h194
    exact (TopologyByExample.CofiniteTopology.not_firstCountableTopology))
theorem fact98 : ¬(SecondCountableTopology (CofiniteTopology ℝ)) :=
  propLogic1 _ _ fact97 (fun _ ↦ «conditional_rule.second-countable-implies-first-countable» (X :=
    (CofiniteTopology ℝ)))
theorem fact99 : ¬(IndiscreteTopology (CofiniteTopology ℝ)) :=
  propLogic0 _ _ fact98 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (CofiniteTopology ℝ)))
theorem fact100 : ¬(TopologyByExample.UltraconnectedSpace (CofiniteTopology ℝ)) :=
  propLogic10 _ _ _ fact96 fact99 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X := (CofiniteTopology ℝ)))
theorem fact101 : ¬(NormalSpace (CofiniteTopology ℝ)) :=
  propLogic8 _ _ _ fact94 fact100 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (CofiniteTopology
    ℝ)))
theorem fact102 : ¬(CompletelyNormalSpace (CofiniteTopology ℝ)) :=
  propLogic0 _ _ fact101 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (CofiniteTopology ℝ)))
theorem fact103 : T0Space (CofiniteTopology ℝ) :=
  propLogic3 _ _ fact95 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (CofiniteTopology ℝ)))
theorem fact104 : ¬(T25Space (CofiniteTopology ℝ)) :=
  propLogic1 _ _ fact90 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (CofiniteTopology ℝ)))
theorem fact105 : ¬(RegularSpace (CofiniteTopology ℝ)) :=
  propLogic12 _ _ _ fact103 fact104 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (CofiniteTopology ℝ)))
theorem fact106 : ¬(CompletelyRegularSpace (CofiniteTopology ℝ)) :=
  propLogic0 _ _ fact105 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (CofiniteTopology ℝ)))
theorem fact107 : PreconnectedSpace (CofiniteTopology ℝ) :=
  have h209 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  have h210 : Uncountable ℝ := (by
    let X := ℝ
    let h_continuum := h209
    exact (TopologyByExample.CofiniteTopology.uncountable_of_continuum_le h_continuum))
  let : Uncountable ℝ := h210
  have h211 : Infinite ℝ := (by
    let X := ℝ
    let h_continuum := h209
    let h_uncountable := h210
    exact (inferInstance))
  let : Infinite ℝ := h211
  (by
    let X := ℝ
    let h_continuum := h209
    let h_uncountable := h210
    let h_infinite := h211
    exact (inferInstance))
theorem fact108 : CountablyCompactSpace (CofiniteTopology ℝ) :=
  propLogic4 _ _ fact89 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (CofiniteTopology ℝ)))
theorem fact109 : TopologyByExample.CountablyParacompactSpace (CofiniteTopology ℝ) :=
  propLogic4 _ _ fact108 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (CofiniteTopology ℝ)))
theorem fact110 : TopologyByExample.CountablyMetacompactSpace (CofiniteTopology ℝ) :=
  propLogic3 _ _ fact109 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (CofiniteTopology
    ℝ)))
theorem fact111 : ¬(DiscreteTopology (CofiniteTopology ℝ)) :=
  propLogic0 _ _ fact91 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (CofiniteTopology ℝ)))
theorem fact112 : ¬(TopologyByExample.FunctionallyHausdorffSpace (CofiniteTopology ℝ)) :=
  propLogic0 _ _ fact104 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (CofiniteTopology ℝ)))
theorem condition113 : Nonempty (CofiniteTopology ℝ) := by
  have h224 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  have h225 : Uncountable ℝ := (by
    let X := ℝ
    let h_continuum := h224
    exact (TopologyByExample.CofiniteTopology.uncountable_of_continuum_le h_continuum))
  let : Uncountable ℝ := h225
  have h226 : Infinite ℝ := (by
    let X := ℝ
    let h_continuum := h224
    let h_uncountable := h225
    exact (inferInstance))
  let : Infinite ℝ := h226
  have h223 : Nonempty (CofiniteTopology ℝ) := (by
    let X := ℝ
    let h_continuum := h224
    let h_uncountable := h225
    let h_infinite := h226
    exact (inferInstance))
  exact h223
theorem fact114 : TopologyByExample.HasClosedPoint (CofiniteTopology ℝ) :=
  have _h227 : Nonempty (CofiniteTopology ℝ) := condition113
  propLogic3 _ _ fact95 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (CofiniteTopology ℝ)))
theorem fact115 : ¬(TopologyByExample.HasDispersionPoint (CofiniteTopology ℝ)) :=
  propLogic1 _ _ fact88 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (CofiniteTopology ℝ)))
theorem fact116 : TopologyByExample.LocallyArcConnectedSpace (CofiniteTopology ℝ) :=
  have h232 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  (by
    let X := ℝ
    let h_continuum := h232
    exact (TopologyByExample.ArcExampleCoverage.cofinite_local h_continuum))
theorem fact117 : LocallyConnectedSpace (CofiniteTopology ℝ) :=
  (by
    let X := ℝ
    exact (TopologyByExample.CofiniteTopology.locallyConnectedSpace))
theorem fact118 : LocallyPathConnectedSpace (CofiniteTopology ℝ) :=
  propLogic4 _ _ fact116 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (CofiniteTopology
    ℝ)))
theorem fact119 : ParacompactSpace (CofiniteTopology ℝ) :=
  propLogic4 _ _ fact89 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (CofiniteTopology ℝ)))
theorem fact120 : TopologyByExample.PathPreconnectedSpace (CofiniteTopology ℝ) :=
  propLogic4 _ _ fact87 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (CofiniteTopology ℝ)))
theorem fact121 : ¬(PerfectlyNormalSpace (CofiniteTopology ℝ)) :=
  propLogic9 _ _ _ fact108 fact97 (fun _ _ ↦
    «conditional_rule.countably-compact-perfectly-normal-implies-first-countable» (X :=
    (CofiniteTopology ℝ)))
theorem fact122 : ¬(Subsingleton (CofiniteTopology ℝ)) :=
  propLogic1 _ _ fact88 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (CofiniteTopology ℝ)))
theorem fact123 : ¬(TopologyByExample.ScatteredSpace (CofiniteTopology ℝ)) :=
  propLogic11 _ _ _ fact87 fact122 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (CofiniteTopology ℝ)))
theorem fact124 : ¬(TotallyDisconnectedSpace (CofiniteTopology ℝ)) :=
  propLogic9 _ _ _ fact107 fact122 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X := (CofiniteTopology
    ℝ)))
theorem fact125 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (CofiniteTopology ℝ)) :=
  propLogic48 _ _ _ fact120 fact122 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (CofiniteTopology ℝ)))
theorem fact126 : ¬(TotallySeparatedSpace (CofiniteTopology ℝ)) :=
  propLogic1 _ _ fact90 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (CofiniteTopology ℝ)))
theorem fact127 : ¬(ZeroDimensionalSpace (CofiniteTopology ℝ)) :=
  propLogic48 _ _ _ fact103 fact126 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X := (CofiniteTopology ℝ)))
theorem fact128 : TopologyByExample.ArcConnectedSpace (ℝ × WithTopology Bool ⊤) :=
    TopologyByExample.arcConnectedSpace_real_prod_indiscrete
theorem fact129 : TopologyByExample.ArcConnectedSpace (ℕ → (ℝ × WithTopology Bool ⊤)) :=
  propLogic3 _ _ fact128 (fun _ ↦ «conditional_rule.countable-power-arc-connected» (X := (ℝ ×
    WithTopology Bool ⊤)))
theorem fact130 : CompletelyRegularSpace ℝ :=
  propLogic3 _ _ fact55 (fun _ ↦ «conditional_rule.realcompact-implies-completely-regular» (X :=
    (ℝ)))
theorem fact131 : RegularSpace ℝ :=
  propLogic4 _ _ fact130 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X := (ℝ)))
theorem fact132 : IndiscreteTopology (WithTopology Bool ⊤) :=
  (by
    let X := WithTopology Bool ⊤
    exact (inferInstance))
theorem fact133 : ZeroDimensionalSpace (WithTopology Bool ⊤) :=
  propLogic4 _ _ fact132 (fun _ ↦ «conditional_rule.indiscrete-implies-zero-dimensional» (X :=
    (WithTopology Bool ⊤)))
theorem fact134 : CompletelyRegularSpace (WithTopology Bool ⊤) :=
  propLogic3 _ _ fact133 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (WithTopology Bool ⊤)))
theorem fact135 : RegularSpace (WithTopology Bool ⊤) :=
  propLogic4 _ _ fact134 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (WithTopology Bool ⊤)))
theorem fact136 : RegularSpace (ℝ × WithTopology Bool ⊤) :=
  propLogic36 _ _ _ fact131 fact135 (fun _ _ ↦ «conditional_rule.product-regular.forward» (X :=
    (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact137 : RegularSpace (ℕ → (ℝ × WithTopology Bool ⊤)) :=
  propLogic26 _ _ fact136 («conditional_rule.countable-power-regular» (X := (ℝ × WithTopology Bool
    ⊤)))
theorem fact138 : TopologyByExample.EmbeddableInRealLine ℝ :=
    TopologyByExample.PolishSpaces.realLine_embeddableInRealLine
theorem fact139 : SecondCountableTopology ℝ :=
  propLogic4 _ _ fact138 (fun _ ↦
    «conditional_rule.embeddable-in-real-line-implies-second-countable» (X := (ℝ)))
theorem fact140 : SecondCountableTopology (WithTopology Bool ⊤) :=
  (by
    let X := WithTopology Bool ⊤
    exact (inferInstance))
theorem fact141 : SecondCountableTopology (ℝ × WithTopology Bool ⊤) :=
  propLogic36 _ _ _ fact139 fact140 (fun _ _ ↦ «conditional_rule.product-second-countable» (X :=
    (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact142 : SecondCountableTopology (ℕ → (ℝ × WithTopology Bool ⊤)) :=
  propLogic26 _ _ fact141 («conditional_rule.countable-power-second-countable» (X := (ℝ ×
    WithTopology Bool ⊤)))
theorem fact143 : HereditarilyLindelofSpace (ℕ → (ℝ × WithTopology Bool ⊤)) :=
  propLogic3 _ _ fact142 (fun _ ↦ «conditional_rule.second-countable-implies-hereditarily-lindelof»
    (X := (ℕ → (ℝ × WithTopology Bool ⊤))))
theorem fact144 : PerfectlyNormalSpace (ℕ → (ℝ × WithTopology Bool ⊤)) :=
  propLogic42 _ _ _ fact137 fact143 (fun _ _ ↦
    «conditional_rule.regular-hereditarily-lindelof-implies-perfectly-normal» (X := (ℕ → (ℝ ×
    WithTopology Bool ⊤))))
theorem fact145 : CompletelyNormalSpace (ℕ → (ℝ × WithTopology Bool ⊤)) :=
  propLogic3 _ _ fact144 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (ℕ → (ℝ × WithTopology Bool ⊤))))
theorem fact146 : ¬(Subsingleton (WithTopology Bool ⊤)) :=
  have h288 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h288
  (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h288
    exact (not_subsingleton X))
theorem fact147 : ¬(T0Space (WithTopology Bool ⊤)) :=
  propLogic9 _ _ _ fact132 fact146 (fun _ _ ↦ «conditional_rule.indiscrete-t0-implies-subsingleton»
    (X := (WithTopology Bool ⊤)))
theorem condition148 : Nonempty (WithTopology Bool ⊤) := by
  have h292 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h292
  have h291 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h292
    exact (inferInstance))
  exact h291
theorem fact149 : ¬(T0Space (ℝ × WithTopology Bool ⊤)) :=
  have _h290 : Nonempty ℝ := condition35
  have _h293 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact147 («conditional_rule.product-t0» (X := (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact150 : ¬(T0Space (ℕ → (ℝ × WithTopology Bool ⊤))) :=
  propLogic23 _ _ fact149 («conditional_rule.countable-power-t0» (X := (ℝ × WithTopology Bool ⊤)))
theorem fact151 : LocallyPathConnectedSpace (WithTopology Bool ⊤) :=
  propLogic4 _ _ fact132 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (WithTopology Bool ⊤)))
theorem fact152 : ¬(DiscreteTopology (WithTopology Bool ⊤)) :=
  propLogic8 _ _ _ fact132 fact146 (fun _ _ ↦
    «conditional_rule.discrete-indiscrete-implies-subsingleton» (X := (WithTopology Bool ⊤)))
theorem fact153 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (WithTopology Bool ⊤)) :=
  propLogic10 _ _ _ fact151 fact152 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (WithTopology Bool ⊤)))
theorem fact154 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (ℝ × WithTopology Bool ⊤)) :=
  have _h304 : Nonempty ℝ := condition35
  have _h305 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact153 («conditional_rule.product-totally-path-disconnected» (X := (ℝ)) (Y :=
    (WithTopology Bool ⊤)))
theorem fact155 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (ℕ → (ℝ × WithTopology Bool
    ⊤))) :=
  propLogic23 _ _ fact154 («conditional_rule.countable-power-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)))
theorem fact156 : TopologyByExample.ArcConnectedSpace TopologyByExample.InterlockingInterval :=
    TopologyByExample.InterlockingInterval.arcConnectedSpace
theorem fact157 : TopologyByExample.ArcConnectedSpace (ℕ →
    (TopologyByExample.InterlockingInterval)) :=
  propLogic4 _ _ fact156 (fun _ ↦ «conditional_rule.countable-power-arc-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact158 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.InterlockingInterval :=
    TopologyByExample.InterlockingInterval.locallyArcConnectedSpace
theorem fact159 : TopologyByExample.LocallyArcConnectedSpace (ℕ →
    (TopologyByExample.InterlockingInterval)) :=
  propLogic57 _ _ _ fact156 fact158
    («conditional_rule.countable-power-arc-connected-locally-arc-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact160 : PreirreducibleSpace TopologyByExample.InterlockingInterval :=
    TopologyByExample.InterlockingInterval.instPreirreducibleSpace
theorem fact161 : LocallyConnectedSpace TopologyByExample.InterlockingInterval :=
  propLogic4 _ _ fact160 (fun _ ↦ «conditional_rule.open-sets-meet-locally-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact162 : TopologyByExample.PathPreconnectedSpace TopologyByExample.InterlockingInterval :=
  propLogic4 _ _ fact156 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact163 : PreconnectedSpace TopologyByExample.InterlockingInterval :=
  propLogic3 _ _ fact162 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact164 : LocallyConnectedSpace (ℕ → (TopologyByExample.InterlockingInterval)) :=
  propLogic59 _ _ _ fact161 fact163 («conditional_rule.countable-power-locally-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact165 : LocallyPathConnectedSpace TopologyByExample.InterlockingInterval :=
  propLogic4 _ _ fact158 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact166 : LocallyPathConnectedSpace (ℕ → (TopologyByExample.InterlockingInterval)) :=
  propLogic37 _ _ _ fact165 fact162 («conditional_rule.countable-power-locally-path-connected» (X
    := (TopologyByExample.InterlockingInterval)))
theorem fact167 : ¬(T0Space TopologyByExample.InterlockingInterval) :=
    TopologyByExample.InterlockingInterval.not_t0Space
theorem fact168 : ¬(T0Space (ℕ → (TopologyByExample.InterlockingInterval))) :=
  propLogic13 _ _ fact167 («conditional_rule.countable-power-t0» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact169 : ¬(T1Space TopologyByExample.InterlockingInterval) :=
  propLogic1 _ _ fact167 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact170 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.InterlockingInterval) :=
  propLogic1 _ _ fact169 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact171 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (ℕ →
    (TopologyByExample.InterlockingInterval))) :=
  propLogic13 _ _ fact170 («conditional_rule.countable-power-totally-path-disconnected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact172 : ¬(CompactSpace (ℝ × WithTopology Bool ⊤)) :=
  have _h333 : Nonempty ℝ := condition35
  have _h334 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic76 _ _ _ fact37 («conditional_rule.product-compact» (X := (ℝ)) (Y := (WithTopology Bool
    ⊤)))
theorem fact173 : Countable (WithTopology Bool ⊤) := inferInstance
theorem fact174 : ¬(TopologyByExample.ScatteredSpace (WithTopology Bool ⊤)) :=
  propLogic0 _ _ fact147 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (WithTopology Bool
    ⊤)))
theorem fact175 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (WithTopology Bool ⊤)) :=
  propLogic8 _ _ _ fact173 fact174 (fun _ _ ↦
    «conditional_rule.completely-metrizable-countable-implies-scattered» (X := (WithTopology Bool
    ⊤)))
theorem fact176 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (ℝ × WithTopology Bool ⊤)) :=
  have _h341 : Nonempty ℝ := condition35
  have _h342 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact175 («conditional_rule.product-completely-metrizable» (X := (ℝ)) (Y :=
    (WithTopology Bool ⊤)))
theorem fact177 : ∃ o : LinearOrder ℝ, @OrderTopology ℝ _ o.toPreorder :=
    TopologyByExample.PolishSpaces.realLine_linearlyOrderable
theorem fact178 : CompletelyNormalSpace ℝ := by
  infer_instance
theorem fact179 : CompletelyNormalSpace (ℝ × WithTopology Bool ⊤) :=
  have _h347 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic61 _ _ _ fact132 fact178 («conditional_rule.product-indiscrete-completely-normal» (X :=
    (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact180 : CompletelyRegularSpace (ℝ × WithTopology Bool ⊤) :=
  propLogic36 _ _ _ fact130 fact134 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact181 : TopologyByExample.PathPreconnectedSpace ℝ :=
    TopologyByExample.RealLine.pathPreconnectedSpace
theorem fact182 : PreconnectedSpace ℝ :=
  propLogic3 _ _ fact181 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (ℝ)))
theorem fact183 : PreconnectedSpace (WithTopology Bool ⊤) :=
  propLogic3 _ _ fact132 (fun _ ↦ «conditional_rule.indiscrete-connected» (X := (WithTopology Bool
    ⊤)))
theorem fact184 : PreconnectedSpace (ℝ × WithTopology Bool ⊤) :=
  propLogic36 _ _ _ fact182 fact183 (fun _ _ ↦ «conditional_rule.product-connected.forward» (X :=
    (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact185 : SigmaCompactSpace ℝ ∧ WeaklyLocallyCompactSpace ℝ :=
    TopologyByExample.RealLine.sigmaLocallyCompact
theorem fact186 : SigmaCompactSpace ℝ :=
  propLogic3 _ _ fact185 (fun h1 ↦ «conditional_rule.sigma-locally-compact-implies-sigma-compact»
    (X := (ℝ)) (h1 := h1))
theorem fact187 : TopologyByExample.MetacompactSpace ℝ :=
  propLogic5 _ _ _ fact186 fact44 (fun _ _ ↦
    «conditional_rule.sigma-compact-t2-implies-metacompact» (X := (ℝ)))
theorem fact188 : TopologyByExample.CountablyMetacompactSpace ℝ :=
  propLogic3 _ _ fact187 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (ℝ)))
theorem fact189 : CompactSpace (WithTopology Bool ⊤) :=
  (by
    let X := WithTopology Bool ⊤
    exact (inferInstance))
theorem fact190 : TopologyByExample.CountablyMetacompactSpace (ℝ × WithTopology Bool ⊤) :=
  propLogic77 _ _ _ _ _ fact188 fact189
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (ℝ)) (Y := (WithTopology
    Bool ⊤)))
theorem fact191 : ¬(DiscreteTopology ℝ) :=
  propLogic66 _ _ _ fact182 fact46 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X := (ℝ)))
theorem fact192 : ¬(DiscreteTopology (ℝ × WithTopology Bool ⊤)) :=
  have _h369 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic32 _ _ fact191 («conditional_rule.product-discrete-first-factor» (X := (ℝ)) (Y :=
    (WithTopology Bool ⊤)))
theorem fact193 : PreirreducibleSpace (WithTopology Bool ⊤) :=
  propLogic3 _ _ fact132 (fun _ ↦ «conditional_rule.indiscrete-implies-hyperconnected» (X :=
    (WithTopology Bool ⊤)))
theorem fact194 : TopologyByExample.StronglyConnectedSpace (WithTopology Bool ⊤) :=
  propLogic4 _ _ fact193 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (WithTopology Bool ⊤)))
theorem fact195 : ¬(TopologyByExample.FunctionallyHausdorffSpace (WithTopology Bool ⊤)) :=
  propLogic12 _ _ _ fact194 fact146 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (WithTopology Bool ⊤)))
theorem fact196 : ¬(TopologyByExample.FunctionallyHausdorffSpace (ℝ × WithTopology Bool ⊤)) :=
  have _h378 : Nonempty ℝ := condition35
  have _h379 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact195 («conditional_rule.product-functionally-hausdorff» (X := (ℝ)) (Y :=
    (WithTopology Bool ⊤)))
theorem fact197 : TopologicalSpace.IsCompletelyMetrizableSpace ℝ :=
    TopologyByExample.RealLine.isCompletelyMetrizableSpace
theorem fact198 : BaireSpace ℝ :=
  propLogic3 _ _ fact197 (fun _ ↦ «conditional_rule.completely-metrizable-implies-baire» (X := (ℝ)))
theorem fact199 : TopologyByExample.AdmitsTopologicalGroupStructure ℝ :=
    TopologyByExample.PolishSpaces.realLine_admitsTopologicalGroupStructure
theorem fact200 : TopologyByExample.BihomogeneousSpace ℝ :=
  propLogic4 _ _ fact199 (fun _ ↦
    «conditional_rule.admits-topological-group-structure-implies-bihomogeneous» (X := (ℝ)))
theorem fact201 : TopologyByExample.HomogeneousSpace ℝ :=
  propLogic4 _ _ fact200 (fun _ ↦ «conditional_rule.bihomogeneous-implies-homogeneous» (X := (ℝ)))
theorem fact202 : ¬(TopologyByExample.HasIsolatedPoint ℝ) :=
  propLogic7 _ _ _ fact201 fact191 (fun _ _ ↦
    «conditional_rule.homogeneous-has-isolated-point-implies-discrete» (X := (ℝ)))
theorem fact203 : ¬(TotallyDisconnectedSpace (WithTopology Bool ⊤)) :=
  propLogic9 _ _ _ fact183 fact152 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (WithTopology Bool
    ⊤)))
theorem fact204 : ¬(TopologyByExample.HasCountableDispersionSet (ℝ × WithTopology Bool ⊤)) :=
  have _h392 : Nonempty ℝ := condition35
  have _h393 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic78 _ _ _ _ _ _ _ _ _ _ _ _ _ fact198 fact67 fact202 fact203
    («conditional_rule.product-cds-polish-clauses» (X := (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact205 : TopologyByExample.LocallyArcConnectedSpace (ℝ × WithTopology Bool ⊤) :=
    TopologyByExample.locallyArcConnectedSpace_real_prod_indiscrete
theorem fact206 : LocallyPathConnectedSpace ℝ :=
    TopologyByExample.RealLine.locallyPathConnectedSpace
theorem fact207 : LocallyConnectedSpace ℝ :=
  propLogic3 _ _ fact206 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (ℝ)))
theorem fact208 : LocallyConnectedSpace (WithTopology Bool ⊤) :=
  propLogic3 _ _ fact151 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (WithTopology Bool
    ⊤)))
theorem fact209 : LocallyConnectedSpace (ℝ × WithTopology Bool ⊤) :=
  propLogic36 _ _ _ fact207 fact208 (fun _ _ ↦ «conditional_rule.product-locally-connected.forward»
    (X := (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact210 : LocallyPathConnectedSpace (ℝ × WithTopology Bool ⊤) :=
  propLogic4 _ _ fact205 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (ℝ × WithTopology
    Bool ⊤)))
theorem fact211 : TopologyByExample.PathPreconnectedSpace (WithTopology Bool ⊤) :=
  propLogic4 _ _ fact132 (fun _ ↦ «conditional_rule.indiscrete-implies-path-connected» (X :=
    (WithTopology Bool ⊤)))
theorem fact212 : ¬(TopologyByExample.ArcConnectedSpace (WithTopology Bool ⊤)) :=
  propLogic12 _ _ _ fact173 fact146 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (WithTopology Bool ⊤)))
theorem fact213 : ¬(T2Space (WithTopology Bool ⊤)) :=
  propLogic10 _ _ _ fact211 fact212 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (WithTopology Bool ⊤)))
theorem fact214 : ¬(TopologicalSpace.MetrizableSpace (WithTopology Bool ⊤)) :=
  propLogic0 _ _ fact213 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (WithTopology Bool
    ⊤)))
theorem fact215 : ¬(TopologicalSpace.MetrizableSpace (ℝ × WithTopology Bool ⊤)) :=
  have _h412 : Nonempty ℝ := condition35
  have _h413 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact214 («conditional_rule.product-metrizable» (X := (ℝ)) (Y := (WithTopology
    Bool ⊤)))
theorem fact216 : NormalSpace ℝ :=
  propLogic4 _ _ fact178 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X := (ℝ)))
theorem fact217 : TopologicalSpace.MetrizableSpace ℝ :=
  propLogic4 _ _ fact197 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (ℝ)))
theorem fact218 : PerfectlyNormalSpace ℝ :=
  propLogic4 _ _ fact217 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X := (ℝ)))
theorem fact219 : TopologyByExample.CountablyParacompactSpace ℝ :=
  propLogic3 _ _ fact218 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (ℝ)))
theorem fact220 : NormalSpace (ℝ × WithTopology Bool ⊤) :=
  propLogic79 _ _ _ _ _ _ _ _ _ _ _ fact216 fact219 fact189 fact135 fact140
    («conditional_rule.product-normal-compact-regular-second-countable» (X := (ℝ)) (Y :=
    (WithTopology Bool ⊤)))
theorem fact221 : ParacompactSpace ℝ :=
  propLogic4 _ _ fact217 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X := (ℝ)))
theorem fact222 : ParacompactSpace (ℝ × WithTopology Bool ⊤) :=
  propLogic80 _ _ _ fact221 fact189 («conditional_rule.product-paracompact-compact» (X := (ℝ)) (Y
    := (WithTopology Bool ⊤)))
theorem fact223 : TopologyByExample.PathPreconnectedSpace (ℝ × WithTopology Bool ⊤) :=
  propLogic4 _ _ fact128 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X := (ℝ
    × WithTopology Bool ⊤)))
theorem fact224 : PerfectlyNormalSpace (ℝ × WithTopology Bool ⊤) :=
  have _h432 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic81 _ _ _ fact132 fact218 («conditional_rule.product-indiscrete-perfectly-normal» (X :=
    (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact225 : ¬(TopologyByExample.ScatteredSpace (ℝ × WithTopology Bool ⊤)) :=
  have _h435 : Nonempty ℝ := condition35
  have _h436 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact174 («conditional_rule.product-scattered» (X := (ℝ)) (Y := (WithTopology
    Bool ⊤)))
theorem fact226 : ¬(TopologyByExample.StronglyConnectedSpace (ℝ × WithTopology Bool ⊤)) :=
  have _h439 : Nonempty ℝ := condition35
  have _h440 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic76 _ _ _ fact72 («conditional_rule.product-strongly-connected» (X := (ℝ)) (Y :=
    (WithTopology Bool ⊤)))
theorem fact227 : ¬(Subsingleton (ℝ × WithTopology Bool ⊤)) :=
  propLogic1 _ _ fact192 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (ℝ ×
    WithTopology Bool ⊤)))
theorem fact228 : ¬(T1Space (WithTopology Bool ⊤)) :=
  propLogic1 _ _ fact147 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (WithTopology Bool ⊤)))
theorem fact229 : ¬(T1Space (ℝ × WithTopology Bool ⊤)) :=
  have _h447 : Nonempty ℝ := condition35
  have _h448 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact228 («conditional_rule.product-t1» (X := (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact230 : ¬(T2Space (ℝ × WithTopology Bool ⊤)) :=
  have _h451 : Nonempty ℝ := condition35
  have _h452 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact213 («conditional_rule.product-t2» (X := (ℝ)) (Y := (WithTopology Bool ⊤)))
theorem fact231 : ¬(TotallyDisconnectedSpace (ℝ × WithTopology Bool ⊤)) :=
  have _h455 : Nonempty ℝ := condition35
  have _h456 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact203 («conditional_rule.product-totally-disconnected» (X := (ℝ)) (Y :=
    (WithTopology Bool ⊤)))
theorem fact232 : ¬(TotallySeparatedSpace (WithTopology Bool ⊤)) :=
  propLogic1 _ _ fact213 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (WithTopology Bool ⊤)))
theorem fact233 : ¬(TotallySeparatedSpace (ℝ × WithTopology Bool ⊤)) :=
  have _h461 : Nonempty ℝ := condition35
  have _h462 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact232 («conditional_rule.product-totally-separated» (X := (ℝ)) (Y :=
    (WithTopology Bool ⊤)))
theorem fact234 : ¬(T25Space (WithTopology Bool ⊤)) :=
  propLogic1 _ _ fact213 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (WithTopology Bool
    ⊤)))
theorem fact235 : ¬(T25Space (ℝ × WithTopology Bool ⊤)) :=
  have _h467 : Nonempty ℝ := condition35
  have _h468 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic60 _ _ _ fact234 («conditional_rule.product-urysohn» (X := (ℝ)) (Y := (WithTopology Bool
    ⊤)))
theorem fact236 : ¬(IndiscreteTopology ℝ) :=
  propLogic1 _ _ fact37 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X := (ℝ)))
theorem fact237 : ¬(ZeroDimensionalSpace ℝ) :=
  propLogic9 _ _ _ fact182 fact236 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (ℝ)))
theorem fact238 : ¬(ZeroDimensionalSpace (ℝ × WithTopology Bool ⊤)) :=
  have _h475 : Nonempty ℝ := condition35
  have _h476 : Nonempty (WithTopology Bool ⊤) := condition148
  propLogic76 _ _ _ fact237 («conditional_rule.product-zero-dimensional» (X := (ℝ)) (Y :=
    (WithTopology Bool ⊤)))
theorem fact239 : T2Space TopologyByExample.HewittCondensedComb :=
    TopologyByExample.HewittCondensedComb.t2Space
theorem fact240 : TopologyByExample.PathPreconnectedSpace TopologyByExample.HewittCondensedComb :=
    TopologyByExample.HewittCondensedComb.pathPreconnectedSpace
theorem fact241 : TopologyByExample.ArcConnectedSpace TopologyByExample.HewittCondensedComb :=
  propLogic49 _ _ _ fact239 fact240 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact242 : RegularSpace TopologyByExample.HewittCondensedComb :=
    TopologyByExample.HewittCondensedComb.regularSpace
theorem fact243 : T1Space TopologyByExample.HewittCondensedComb :=
  propLogic3 _ _ fact239 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact244 : T0Space TopologyByExample.HewittCondensedComb :=
  propLogic3 _ _ fact243 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact245 : TopologyByExample.StronglyConnectedSpace TopologyByExample.HewittCondensedComb
    := TopologyByExample.HewittCondensedComb.stronglyConnectedSpace
theorem fact246 : ¬(Subsingleton TopologyByExample.HewittCondensedComb) :=
    TopologyByExample.HewittCondensedComb.not_subsingleton
theorem fact247 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittCondensedComb) :=
  propLogic12 _ _ _ fact245 fact246 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact248 : ¬(CompletelyRegularSpace TopologyByExample.HewittCondensedComb) :=
  propLogic38 _ _ _ fact244 fact247 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact249 : ¬(WeaklyLocallyCompactSpace TopologyByExample.HewittCondensedComb) :=
  propLogic27 _ _ _ fact242 fact248 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact250 : ¬(CompactSpace TopologyByExample.HewittCondensedComb) :=
  propLogic0 _ _ fact249 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact251 : ¬(TopologyByExample.SubmetrizableSpace TopologyByExample.HewittCondensedComb) :=
  propLogic1 _ _ fact247 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.HewittCondensedComb)))
theorem fact252 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.HewittCondensedComb) :=
  propLogic0 _ _ fact251 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact253 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittCondensedComb) :=
  propLogic0 _ _ fact252 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact254 : R0Space TopologyByExample.HewittCondensedComb :=
  propLogic3 _ _ fact242 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact255 : ¬(LocallyConnectedSpace TopologyByExample.HewittCondensedComb) :=
    TopologyByExample.HewittCondensedComb.not_locallyConnectedSpace
theorem fact256 : ¬(LocallyPathConnectedSpace TopologyByExample.HewittCondensedComb) :=
  propLogic1 _ _ fact255 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact257 : ¬(IndiscreteTopology TopologyByExample.HewittCondensedComb) :=
  propLogic0 _ _ fact256 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.HewittCondensedComb)))
theorem fact258 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.HewittCondensedComb) :=
  propLogic10 _ _ _ fact254 fact257 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact259 : ¬(NormalSpace TopologyByExample.HewittCondensedComb) :=
  propLogic8 _ _ _ fact245 fact258 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact260 : ¬(CompletelyNormalSpace TopologyByExample.HewittCondensedComb) :=
  propLogic0 _ _ fact259 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact261 : PreconnectedSpace TopologyByExample.HewittCondensedComb :=
  propLogic3 _ _ fact240 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact262 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittCondensedComb :=
    TopologyByExample.HewittCondensedComb.countablyMetacompactSpace
theorem fact263 : ¬(DiscreteTopology TopologyByExample.HewittCondensedComb) :=
  propLogic0 _ _ fact255 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem condition264 : Nonempty TopologyByExample.HewittCondensedComb := by
  have h515 : Nonempty TopologyByExample.HewittCondensedComb := inferInstance
  exact h515
theorem fact265 : TopologyByExample.HasClosedPoint TopologyByExample.HewittCondensedComb :=
  have _h516 : Nonempty TopologyByExample.HewittCondensedComb := condition264
  propLogic3 _ _ fact243 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact266 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittCondensedComb) :=
  propLogic48 _ _ _ fact240 fact246 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact267 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.HewittCondensedComb) :=
  propLogic12 _ _ _ fact243 fact266 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact268 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittCondensedComb) :=
  propLogic0 _ _ fact256 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact269 : ¬(ParacompactSpace TopologyByExample.HewittCondensedComb) :=
  propLogic39 _ _ _ fact239 fact259 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.HewittCondensedComb)))
theorem fact270 : ¬(PerfectlyNormalSpace TopologyByExample.HewittCondensedComb) :=
  propLogic1 _ _ fact260 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.HewittCondensedComb)))
theorem fact271 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.HewittCondensedComb) :=
  propLogic11 _ _ _ fact241 fact246 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact272 : ¬(TotallyDisconnectedSpace TopologyByExample.HewittCondensedComb) :=
  propLogic0 _ _ fact266 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact273 : ¬(TotallySeparatedSpace TopologyByExample.HewittCondensedComb) :=
  propLogic1 _ _ fact247 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact274 : T25Space TopologyByExample.HewittCondensedComb :=
  propLogic36 _ _ _ fact244 fact242 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact275 : ¬(ZeroDimensionalSpace TopologyByExample.HewittCondensedComb) :=
  propLogic48 _ _ _ fact244 fact273 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact276 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.HewittTelophase) :=
    TopologyByExample.HewittTelophase.not_arcConnectedSpace
theorem fact277 : ¬(ParacompactSpace TopologyByExample.HewittTelophase) :=
    TopologyByExample.CompactParacompactProfiles.hewittTelophase_not_paracompactSpace
theorem fact278 : ¬(CompactSpace TopologyByExample.HewittTelophase) :=
  propLogic0 _ _ fact277 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact279 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.HewittTelophase) :=
  propLogic0 _ _ fact277 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact280 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittTelophase) :=
  propLogic0 _ _ fact279 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact281 : TopologyByExample.StronglyConnectedSpace TopologyByExample.HewittTelophase :=
    TopologyByExample.HewittTelophase.stronglyConnectedSpace
theorem fact282 : TopologyByExample.LocallyArcConnectedSpace TopologyByExample.HewittTelophase :=
    TopologyByExample.HewittTelophase.locallyArcConnectedSpace
theorem fact283 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.HewittTelophase) :=
  propLogic10 _ _ _ fact282 fact276 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact284 : ¬(NormalSpace TopologyByExample.HewittTelophase) :=
  propLogic8 _ _ _ fact281 fact283 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact285 : ¬(CompletelyNormalSpace TopologyByExample.HewittTelophase) :=
  propLogic0 _ _ fact284 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact286 : ¬(IndiscreteTopology TopologyByExample.HewittTelophase) :=
  propLogic39 _ _ _ fact282 fact276 (fun _ _ ↦
    «conditional_rule.indiscrete-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact287 : ¬(CompletelyRegularSpace TopologyByExample.HewittTelophase) :=
  propLogic2 _ _ _ fact281 fact286 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact288 : PreconnectedSpace TopologyByExample.HewittTelophase :=
  propLogic3 _ _ fact281 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact289 : ¬(DiscreteTopology TopologyByExample.HewittTelophase) :=
  propLogic0 _ _ fact279 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact290 : ¬(Subsingleton TopologyByExample.HewittTelophase) :=
  propLogic1 _ _ fact276 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact291 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittTelophase) :=
  propLogic12 _ _ _ fact281 fact290 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact292 : T1Space TopologyByExample.HewittTelophase :=
    TopologyByExample.HewittTelophase.t1Space
theorem condition293 : Nonempty TopologyByExample.HewittTelophase := by
  have h563 : Nonempty TopologyByExample.HewittTelophase := inferInstance
  exact h563
theorem fact294 : TopologyByExample.HasClosedPoint TopologyByExample.HewittTelophase :=
  have _h564 : Nonempty TopologyByExample.HewittTelophase := condition293
  propLogic3 _ _ fact292 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact295 : LocallyPathConnectedSpace TopologyByExample.HewittTelophase :=
  propLogic4 _ _ fact282 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact296 : LocallyConnectedSpace TopologyByExample.HewittTelophase :=
  propLogic3 _ _ fact295 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact297 : TopologyByExample.PathPreconnectedSpace TopologyByExample.HewittTelophase :=
  propLogic41 _ _ _ fact288 fact295 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact298 : ¬(PerfectlyNormalSpace TopologyByExample.HewittTelophase) :=
  propLogic1 _ _ fact285 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.HewittTelophase)))
theorem fact299 : ¬(RegularSpace TopologyByExample.HewittTelophase) :=
  propLogic82 _ _ _ _ fact297 fact282 fact276 (fun _ _ _ ↦
    «conditional_rule.regular-path-connected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact300 : ¬(TotallyDisconnectedSpace TopologyByExample.HewittTelophase) :=
  propLogic9 _ _ _ fact288 fact290 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact301 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.HewittTelophase) :=
  propLogic8 _ _ _ fact292 fact300 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact302 : T0Space TopologyByExample.HewittTelophase :=
  propLogic3 _ _ fact292 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact303 : ¬(T2Space TopologyByExample.HewittTelophase) :=
  propLogic83 _ _ _ _ fact288 fact282 fact276 (fun _ _ _ ↦
    «conditional_rule.connected-locally-arc-connected-hausdorff-implies-arc-connected» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact304 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittTelophase) :=
  propLogic10 _ _ _ fact295 fact289 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact305 : ¬(TotallySeparatedSpace TopologyByExample.HewittTelophase) :=
  propLogic1 _ _ fact303 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact306 : ¬(T25Space TopologyByExample.HewittTelophase) :=
  propLogic1 _ _ fact303 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact307 : ¬(ZeroDimensionalSpace TopologyByExample.HewittTelophase) :=
  propLogic9 _ _ _ fact288 fact286 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.HewittTelophase)))
theorem fact308 : ∃ o : LinearOrder TopologyByExample.OpenLongRay, @OrderTopology
    TopologyByExample.OpenLongRay _ o.toPreorder :=
    TopologyByExample.OpenLongRay.exists_linearOrder_orderTopology
theorem fact309 : T2Space TopologyByExample.OpenLongRay := by
  infer_instance
theorem fact310 : T1Space TopologyByExample.OpenLongRay :=
  propLogic3 _ _ fact309 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OpenLongRay)))
theorem condition311 : Nonempty TopologyByExample.OpenLongRay := by
  have h599 : Nonempty TopologyByExample.OpenLongRay := inferInstance
  exact h599
theorem fact312 : TopologyByExample.HasClosedPoint TopologyByExample.OpenLongRay :=
  have _h600 : Nonempty TopologyByExample.OpenLongRay := condition311
  propLogic3 _ _ fact310 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact313 : TopologyByExample.HasClosedPoint (OnePoint TopologyByExample.OpenLongRay) :=
  propLogic33 _ _ fact312 («conditional_rule.one-point-compactification-has-closed-point» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact314 : TopologyByExample.ArcConnectedSpace (OnePoint TopologyByExample.OpenLongRay) :=
    TopologyByExample.LongCircle.arcConnectedSpace
theorem fact315 : TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)) :=
  propLogic61 _ _ _ fact313 fact314 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact316 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic24 _ _ fact313 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact317 : CompactSpace (OnePoint TopologyByExample.OpenLongRay) :=
  propLogic25 _ («conditional_rule.one-point-compactification-compact» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact318 : CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic61 _ _ _ fact313 fact317 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact319 : LocallyConnectedSpace (OnePoint TopologyByExample.OpenLongRay) :=
    TopologyByExample.LongCircle.locallyConnectedSpace
theorem fact320 : LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic81 _ _ _ fact313 fact319 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (OnePoint TopologyByExample.OpenLongRay)))
theorem fact321 : ¬(LocallyPathConnectedSpace (OnePoint TopologyByExample.OpenLongRay)) :=
    TopologyByExample.LongCircle.not_locallyPathConnectedSpace
theorem fact322 : ¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic84 _ _ _ fact313 fact321
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)))
theorem fact323 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic8 _ _ _ fact320 fact322 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact324 : CompletelyNormalSpace TopologyByExample.OpenLongRay := by
  infer_instance
theorem fact325 : WeaklyLocallyCompactSpace TopologyByExample.OpenLongRay :=
    TopologyByExample.OpenLongRay.instWeaklyLocallyCompactSpace
theorem fact326 : CompletelyNormalSpace (OnePoint TopologyByExample.OpenLongRay) :=
  propLogic29 _ _ _ _ fact324 fact309 fact325
    («conditional_rule.one-point-compactification-completely-normal-of-t2» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact327 : CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic61 _ _ _ fact313 fact326 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (OnePoint TopologyByExample.OpenLongRay)))
theorem fact328 : CompletelyRegularSpace (OnePoint TopologyByExample.OpenLongRay) :=
  propLogic30 _ _ _ _ fact309 fact325
    («conditional_rule.one-point-compactification-completely-regular-iff» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact329 : CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic61 _ _ _ fact313 fact328 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (OnePoint TopologyByExample.OpenLongRay)))
theorem fact330 : ¬(CountablyCompactSpace TopologyByExample.OpenLongRay) :=
    TopologyByExample.OpenLongRay.not_countablyCompactSpace
theorem fact331 : ¬(CompactSpace TopologyByExample.OpenLongRay) :=
  propLogic0 _ _ fact330 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact332 : TopologyByExample.PathPreconnectedSpace TopologyByExample.OpenLongRay :=
    TopologyByExample.OpenLongRay.instPathPreconnectedSpace
theorem fact333 : PreconnectedSpace TopologyByExample.OpenLongRay :=
  propLogic3 _ _ fact332 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact334 : PreconnectedSpace (OnePoint TopologyByExample.OpenLongRay) :=
  propLogic31 _ _ _ fact331 fact333 («conditional_rule.one-point-compactification-connected» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact335 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic61 _ _ _ fact313 fact334 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact336 : CountablyCompactSpace (OnePoint TopologyByExample.OpenLongRay) :=
  propLogic4 _ _ fact317 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact337 : TopologyByExample.CountablyParacompactSpace (OnePoint
    TopologyByExample.OpenLongRay) :=
  propLogic4 _ _ fact336 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)))
theorem fact338 : TopologyByExample.CountablyMetacompactSpace (OnePoint
    TopologyByExample.OpenLongRay) :=
  propLogic3 _ _ fact337 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)))
theorem fact339 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)) :=
  propLogic61 _ _ _ fact313 fact338
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)))
theorem fact340 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic47 _ _ fact313 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact341 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic0 _ _ fact340 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact342 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic47 _ _ fact313 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)))
theorem fact343 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic1 _ _ fact342 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact344 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic1 _ _ fact343 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact345 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic1 _ _ fact344 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact346 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic0 _ _ fact345 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact347 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X := (OnePoint
    TopologyByExample.OpenLongRay)))
theorem fact348 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic47 _ _ fact313 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (OnePoint TopologyByExample.OpenLongRay)))
theorem fact349 : ¬(PerfectlyNormalSpace TopologyByExample.OpenLongRay) :=
    TopologyByExample.OpenLongRay.not_perfectlyNormalSpace
theorem fact350 : ¬(PerfectlyNormalSpace (OnePoint TopologyByExample.OpenLongRay)) :=
  propLogic28 _ _ fact349 («conditional_rule.one-point-compactification-perfectly-normal» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact351 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic84 _ _ _ fact313 fact350 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (OnePoint TopologyByExample.OpenLongRay)))
theorem fact352 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic0 _ _ fact351 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact353 : NormalSpace (OnePoint TopologyByExample.OpenLongRay) :=
  propLogic30 _ _ _ _ fact309 fact325 («conditional_rule.one-point-compactification-normal» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact354 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic81 _ _ _ fact313 fact353 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact355 : ParacompactSpace (OnePoint TopologyByExample.OpenLongRay) :=
  propLogic4 _ _ fact317 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)))
theorem fact356 : ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic81 _ _ _ fact313 fact355 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact357 : TopologyByExample.PathPreconnectedSpace (OnePoint TopologyByExample.OpenLongRay)
    :=
  propLogic4 _ _ fact314 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact358 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)) :=
  propLogic81 _ _ _ fact313 fact357 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact359 : RegularSpace (OnePoint TopologyByExample.OpenLongRay) :=
  propLogic30 _ _ _ _ fact309 fact325 («conditional_rule.one-point-compactification-regular-iff» (X
    := (TopologyByExample.OpenLongRay)))
theorem fact360 : RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic81 _ _ _ fact313 fact359 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact361 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic0 _ _ fact342 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact362 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic47 _ _ fact313 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact363 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic47 _ _ fact313 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (OnePoint TopologyByExample.OpenLongRay)))
theorem fact364 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic0 _ _ fact363 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact365 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic1 _ _ fact364 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact366 : T2Space TopologyByExample.RudinArcSpace := inferInstance
theorem fact367 : T1Space TopologyByExample.RudinArcSpace :=
  propLogic3 _ _ fact366 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem condition368 : Nonempty TopologyByExample.RudinArcSpace := by
  have h696 : Nonempty TopologyByExample.RudinArcSpace := inferInstance
  exact h696
theorem fact369 : TopologyByExample.HasClosedPoint TopologyByExample.RudinArcSpace :=
  have _h697 : Nonempty TopologyByExample.RudinArcSpace := condition368
  propLogic3 _ _ fact367 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact370 : PreconnectedSpace TopologyByExample.RudinArcSpace := inferInstance
theorem fact371 : LocallyPathConnectedSpace TopologyByExample.RudinArcSpace := inferInstance
theorem fact372 : TopologyByExample.PathPreconnectedSpace TopologyByExample.RudinArcSpace :=
  propLogic41 _ _ _ fact370 fact371 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact373 : TopologyByExample.ArcConnectedSpace TopologyByExample.RudinArcSpace :=
  propLogic49 _ _ _ fact366 fact372 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact374 : TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic43 _ _ _ fact369 fact373 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact375 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic24 _ _ fact369 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact376 : ¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.RudinArcSpace)
    := TopologyByExample.RudinArcSpace.not_countablyMetacompactSpace
theorem fact377 : ¬(TopologyByExample.MetacompactSpace TopologyByExample.RudinArcSpace) :=
  propLogic1 _ _ fact376 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact378 : ¬(SigmaCompactSpace TopologyByExample.RudinArcSpace) :=
  propLogic39 _ _ _ fact366 fact377 (fun _ _ ↦
    «conditional_rule.sigma-compact-t2-implies-metacompact» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact379 : ¬(CompactSpace TopologyByExample.RudinArcSpace) :=
  propLogic0 _ _ fact378 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact380 : ¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic44 _ _ _ fact369 fact379 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact381 : ¬(CompletelyNormalSpace TopologyByExample.RudinArcSpace) :=
    TopologyByExample.RudinArcSpace.not_completelyNormalSpace
theorem fact382 : ¬(PerfectlyNormalSpace TopologyByExample.RudinArcSpace) :=
  propLogic1 _ _ fact381 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact383 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic46 _ _ _ fact369 fact382 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact384 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact383 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact385 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact384 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact386 : ¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic44 _ _ _ fact369 fact381 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact387 : NormalSpace TopologyByExample.RudinArcSpace := inferInstance
theorem fact388 : R0Space TopologyByExample.RudinArcSpace :=
  propLogic3 _ _ fact367 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact389 : CompletelyRegularSpace TopologyByExample.RudinArcSpace :=
  propLogic5 _ _ _ fact387 fact388 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact390 : CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic43 _ _ _ fact369 fact389 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.RudinArcSpace)))
theorem fact391 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic43 _ _ _ fact369 fact370 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact392 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic44 _ _ _ fact369 fact376
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact393 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic47 _ _ fact369 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact394 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact393 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact395 : LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic45 _ _ _ fact369 fact371
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact396 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic47 _ _ fact369 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact397 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic10 _ _ _ fact395 fact396 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact398 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic1 _ _ fact397 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact399 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact398 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact400 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact401 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic1 _ _ fact375 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact402 : LocallyConnectedSpace TopologyByExample.RudinArcSpace :=
  propLogic3 _ _ fact371 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact403 : LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic45 _ _ _ fact369 fact402 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact404 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic45 _ _ _ fact369 fact387 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact405 : ¬(TopologyByExample.CountablyParacompactSpace TopologyByExample.RudinArcSpace) :=
  propLogic1 _ _ fact376 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact406 : ¬(ParacompactSpace TopologyByExample.RudinArcSpace) :=
  propLogic1 _ _ fact405 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact407 : ¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic46 _ _ _ fact369 fact406 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact408 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic45 _ _ _ fact369 fact372 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact409 : RegularSpace TopologyByExample.RudinArcSpace :=
  propLogic4 _ _ fact389 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact410 : RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic45 _ _ _ fact369 fact409 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact411 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic47 _ _ fact369 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact412 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact411 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact413 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic47 _ _ fact369 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact414 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic1 _ _ fact411 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact415 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic47 _ _ fact369 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.RudinArcSpace)))
theorem fact416 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact415 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact417 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic1 _ _ fact397 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact418 : ¬(TopologyByExample.UltraconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic1 _ _ fact413 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact419 : Cardinal.mk (WithTopology Bool ⊤) < Cardinal.continuum :=
  propLogic3 _ _ fact173 (fun _ ↦ «conditional_rule.countable-implies-cardinality-less-than-c» (X
    := (WithTopology Bool ⊤)))
theorem fact420 : PerfectlyNormalSpace (WithTopology Bool ⊤) :=
  propLogic4 _ _ fact132 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (WithTopology Bool ⊤)))
theorem fact421 : CompletelyNormalSpace (WithTopology Bool ⊤) :=
  propLogic3 _ _ fact420 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (WithTopology Bool ⊤)))
theorem fact422 : CountablyCompactSpace (WithTopology Bool ⊤) :=
  propLogic4 _ _ fact189 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (WithTopology Bool ⊤)))
theorem fact423 : TopologyByExample.CountablyParacompactSpace (WithTopology Bool ⊤) :=
  propLogic3 _ _ fact420 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (WithTopology Bool ⊤)))
theorem fact424 : TopologyByExample.CountablyMetacompactSpace (WithTopology Bool ⊤) :=
  propLogic3 _ _ fact423 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (WithTopology Bool
    ⊤)))
theorem fact425 : TopologyByExample.UltraconnectedSpace (WithTopology Bool ⊤) :=
  propLogic4 _ _ fact132 (fun _ ↦ «conditional_rule.indiscrete-implies-ultraconnected» (X :=
    (WithTopology Bool ⊤)))
theorem fact426 : ¬(TopologyByExample.LocallyArcConnectedSpace (WithTopology Bool ⊤)) :=
  propLogic7 _ _ _ fact425 fact212 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (WithTopology Bool ⊤)))
theorem fact427 : NormalSpace (WithTopology Bool ⊤) :=
  propLogic3 _ _ fact425 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (WithTopology Bool ⊤)))
theorem fact428 : ParacompactSpace (WithTopology Bool ⊤) :=
  propLogic4 _ _ fact189 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (WithTopology Bool ⊤)))
theorem fact429 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic24 _ _ fact369 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact430 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic24 _ _ fact369 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact431 : ¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic44 _ _ _ fact369 fact379 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact432 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic46 _ _ _ fact369 fact382 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact433 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact432 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact434 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact433 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact435 : ¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic44 _ _ _ fact369 fact381 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact436 : CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic43 _ _ _ fact369 fact389 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (TopologyByExample.RudinArcSpace)))
theorem fact437 : PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic43 _ _ _ fact369 fact370 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact438 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic44 _ _ _ fact369 fact376
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact439 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic47 _ _ fact369 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact440 : ¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact439 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact441 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic45 _ _ _ fact369 fact372 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact442 : ¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic10 _ _ _ fact441 fact429 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact443 : ¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic1 _ _ fact442 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact444 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact443 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact445 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic1 _ _ fact430 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact446 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic47 _ _ fact369 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact447 : LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic45 _ _ _ fact369 fact402 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (TopologyByExample.RudinArcSpace)))
theorem fact448 : NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic45 _ _ _ fact369 fact387 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact449 : ¬(ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic46 _ _ _ fact369 fact406 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact450 : RegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)) :=
  propLogic45 _ _ _ fact369 fact409 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact451 : ¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic47 _ _ fact369 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact452 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact451 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact453 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic47 _ _ fact369 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact454 : ¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic1 _ _ fact451 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact455 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))) :=
  propLogic47 _ _ fact369 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.RudinArcSpace)))
theorem fact456 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic0 _ _ fact455 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact457 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) :=
  propLogic1 _ _ fact442 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))
theorem fact458 : Countable TopologyByExample.KirchSpace := inferInstance
theorem fact459 : ¬(TopologyByExample.HasIsolatedPoint TopologyByExample.KirchSpace) :=
    TopologyByExample.KirchSpace.not_hasIsolatedPoint
theorem condition460 : Nonempty TopologyByExample.KirchSpace := by
  have h866 : Nonempty TopologyByExample.KirchSpace := inferInstance
  exact h866
theorem fact461 : ¬(Subsingleton TopologyByExample.KirchSpace) :=
  have _h867 : Nonempty TopologyByExample.KirchSpace := condition460
  propLogic1 _ _ fact459 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-has-isolated-point» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact462 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.KirchSpace) :=
  propLogic12 _ _ _ fact458 fact461 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact463 : T2Space TopologyByExample.KirchSpace := inferInstance
theorem fact464 : LocallyConnectedSpace TopologyByExample.KirchSpace :=
    TopologyByExample.KirchSpace.instLocallyConnectedSpace
theorem fact465 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.KirchSpace) :=
  propLogic85 _ _ _ _ fact463 fact464 fact461 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact466 : Cardinal.mk TopologyByExample.KirchSpace < Cardinal.continuum :=
  propLogic3 _ _ fact458 (fun _ ↦ «conditional_rule.countable-implies-cardinality-less-than-c» (X
    := (TopologyByExample.KirchSpace)))
theorem fact467 : FirstCountableTopology TopologyByExample.KirchSpace := inferInstance
theorem fact468 : ¬(TopologyByExample.SemiregularSpace TopologyByExample.KirchSpace) :=
    TopologyByExample.KirchSpace.not_semiregularSpace
theorem fact469 : ¬(RegularSpace TopologyByExample.KirchSpace) :=
  propLogic0 _ _ fact468 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact470 : ¬(CountablyCompactSpace TopologyByExample.KirchSpace) :=
  propLogic86 _ _ _ _ fact467 fact463 fact469 (fun _ _ _ ↦
    «conditional_rule.first-countable-t2-countably-compact-implies-regular» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact471 : ¬(CompactSpace TopologyByExample.KirchSpace) :=
  propLogic0 _ _ fact470 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact472 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.KirchSpace) :=
  propLogic0 _ _ fact469 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact473 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.KirchSpace) :=
  propLogic0 _ _ fact472 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact474 : T1Space TopologyByExample.KirchSpace :=
  propLogic3 _ _ fact463 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact475 : R0Space TopologyByExample.KirchSpace :=
  propLogic3 _ _ fact474 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact476 : ¬(CompletelyRegularSpace TopologyByExample.KirchSpace) :=
  propLogic0 _ _ fact469 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact477 : ¬(NormalSpace TopologyByExample.KirchSpace) :=
  propLogic39 _ _ _ fact475 fact476 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X := (TopologyByExample.KirchSpace)))
theorem fact478 : ¬(CompletelyNormalSpace TopologyByExample.KirchSpace) :=
  propLogic0 _ _ fact477 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact479 : PreconnectedSpace TopologyByExample.KirchSpace := inferInstance
theorem fact480 : TopologyByExample.MetacompactSpace TopologyByExample.KirchSpace :=
  propLogic6 _ _ _ fact458 fact474 (fun _ _ ↦ «conditional_rule.countable-t1-implies-metacompact»
    (X := (TopologyByExample.KirchSpace)))
theorem fact481 : TopologyByExample.CountablyMetacompactSpace TopologyByExample.KirchSpace :=
  propLogic3 _ _ fact480 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (TopologyByExample.KirchSpace)))
theorem fact482 : ¬(DiscreteTopology TopologyByExample.KirchSpace) :=
  propLogic66 _ _ _ fact479 fact461 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact483 : ¬(T25Space TopologyByExample.KirchSpace) :=
    TopologyByExample.KirchSpace.not_t25Space
theorem fact484 : ¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.KirchSpace) :=
  propLogic0 _ _ fact483 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact485 : TopologyByExample.HasClosedPoint TopologyByExample.KirchSpace :=
  have _h903 : Nonempty TopologyByExample.KirchSpace := condition460
  propLogic3 _ _ fact474 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact486 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.KirchSpace) :=
  propLogic1 _ _ fact465 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact487 : ¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.KirchSpace) :=
  propLogic48 _ _ _ fact466 fact482 (fun _ h2 ↦
    «conditional_rule.locally-arc-connected-less-than-continuum-implies-discrete» (X :=
    (TopologyByExample.KirchSpace)) (h2 := h2))
theorem fact488 : TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.KirchSpace :=
  propLogic41 _ _ _ fact458 fact474 (fun _ _ ↦
    «conditional_rule.countable-t1-implies-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact489 : ¬(LocallyPathConnectedSpace TopologyByExample.KirchSpace) :=
  propLogic7 _ _ _ fact488 fact482 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact490 : ¬(ParacompactSpace TopologyByExample.KirchSpace) :=
  propLogic39 _ _ _ fact463 fact477 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.KirchSpace)))
theorem fact491 : ¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.KirchSpace) :=
  propLogic7 _ _ _ fact463 fact462 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact492 : ¬(PerfectlyNormalSpace TopologyByExample.KirchSpace) :=
  propLogic1 _ _ fact478 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.KirchSpace)))
theorem fact493 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.KirchSpace) :=
  propLogic87 _ _ _ fact459 fact461 (fun _ h2 ↦
    «conditional_rule.scattered-no-isolated-point-implies-subsingleton» (X :=
    (TopologyByExample.KirchSpace)) (h2 := h2))
theorem fact494 : TopologyByExample.StronglyConnectedSpace TopologyByExample.KirchSpace :=
  propLogic41 _ _ _ fact479 fact458 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact495 : T0Space TopologyByExample.KirchSpace :=
  propLogic3 _ _ fact474 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact496 : ¬(TotallyDisconnectedSpace TopologyByExample.KirchSpace) :=
  propLogic9 _ _ _ fact479 fact461 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact497 : ¬(TotallySeparatedSpace TopologyByExample.KirchSpace) :=
  propLogic0 _ _ fact483 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.KirchSpace)))
theorem fact498 : ¬(ZeroDimensionalSpace TopologyByExample.KirchSpace) :=
  propLogic1 _ _ fact476 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.KirchSpace)))
theorem fact499 : TopologyByExample.HasDispersionPoint TopologyByExample.KnasterRudinBouquet :=
    TopologyByExample.KnasterRudinBouquet.hasDispersionPoint
theorem fact500 : TopologyByExample.BiconnectedSpace TopologyByExample.KnasterRudinBouquet :=
  propLogic3 _ _ fact499 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact501 : ¬(CompletelyNormalSpace TopologyByExample.KnasterRudinBouquet) :=
    TopologyByExample.KnasterRudinBouquet.not_completelyNormalSpace
theorem fact502 : ¬(∃ o : LinearOrder TopologyByExample.KnasterRudinBouquet, @OrderTopology
    TopologyByExample.KnasterRudinBouquet _ o.toPreorder) := by
  have h937 : (∃ o : LinearOrder TopologyByExample.KnasterRudinBouquet, @OrderTopology
    TopologyByExample.KnasterRudinBouquet _ o.toPreorder) → (CompletelyNormalSpace
    TopologyByExample.KnasterRudinBouquet) := by
    let X : Type _ := TopologyByExample.KnasterRudinBouquet
    intro h1
    exact («conditional_rule.linearly-orderable-implies-completely-normal» (X := X) (h1 := h1) :
    CompletelyNormalSpace TopologyByExample.KnasterRudinBouquet)
  have h936 : ¬(∃ o : LinearOrder TopologyByExample.KnasterRudinBouquet, @OrderTopology
    TopologyByExample.KnasterRudinBouquet _ o.toPreorder) := propLogic1 (CompletelyNormalSpace
    TopologyByExample.KnasterRudinBouquet) (∃ o : LinearOrder
    TopologyByExample.KnasterRudinBouquet, @OrderTopology TopologyByExample.KnasterRudinBouquet _
    o.toPreorder) fact501 h937
  exact h936
theorem fact503 : ¬(DiscreteTopology TopologyByExample.KnasterRudinBouquet) :=
  propLogic0 _ _ fact502 (fun _ ↦ «conditional_rule.discrete-implies-linearly-orderable» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact504 : ¬(Subsingleton TopologyByExample.KnasterRudinBouquet) :=
  propLogic1 _ _ fact503 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact505 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic12 _ _ _ fact500 fact504 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact506 : T2Space TopologyByExample.KnasterRudinBouquet :=
    TopologyByExample.KnasterRudinBouquet.t2Space
theorem fact507 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterRudinBouquet) :=
    TopologyByExample.KnasterRudinBouquet.not_countablyMetacompactSpace
theorem fact508 : ¬(TopologyByExample.MetacompactSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic1 _ _ fact507 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (TopologyByExample.KnasterRudinBouquet)))
theorem fact509 : ¬(SigmaCompactSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic39 _ _ _ fact506 fact508 (fun _ _ ↦
    «conditional_rule.sigma-compact-t2-implies-metacompact» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact510 : ¬(CompactSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic0 _ _ fact509 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact511 : ¬(PerfectlyNormalSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic1 _ _ fact501 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.KnasterRudinBouquet)))
theorem fact512 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic0 _ _ fact511 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact513 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterRudinBouquet) :=
  propLogic0 _ _ fact512 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact514 : NormalSpace TopologyByExample.KnasterRudinBouquet :=
    TopologyByExample.KnasterRudinBouquet.normalSpace
theorem fact515 : T1Space TopologyByExample.KnasterRudinBouquet :=
  propLogic3 _ _ fact506 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact516 : R0Space TopologyByExample.KnasterRudinBouquet :=
  propLogic3 _ _ fact515 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact517 : CompletelyRegularSpace TopologyByExample.KnasterRudinBouquet :=
  propLogic5 _ _ _ fact514 fact516 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact518 : PreconnectedSpace TopologyByExample.KnasterRudinBouquet :=
  propLogic4 _ _ fact500 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact519 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.KnasterRudinBouquet) :=
  propLogic1 _ _ fact507 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact520 : T0Space TopologyByExample.KnasterRudinBouquet :=
  propLogic3 _ _ fact515 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact521 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterRudinBouquet :=
  propLogic6 _ _ _ fact517 fact520 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem condition522 : Nonempty TopologyByExample.KnasterRudinBouquet := by
  have h968 : Nonempty TopologyByExample.KnasterRudinBouquet := inferInstance
  exact h968
theorem fact523 : TopologyByExample.HasClosedPoint TopologyByExample.KnasterRudinBouquet :=
  have _h969 : Nonempty TopologyByExample.KnasterRudinBouquet := condition522
  propLogic3 _ _ fact515 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact524 : ¬(IndiscreteTopology TopologyByExample.KnasterRudinBouquet) :=
  propLogic0 _ _ fact511 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact525 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterRudinBouquet) :=
  propLogic9 _ _ _ fact500 fact503 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact526 : ¬(LocallyConnectedSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic88 _ _ _ _ _ fact520 fact514 fact499 fact501 (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-completely-normal» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact527 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterRudinBouquet :=
  propLogic36 _ _ _ fact515 fact500 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact528 : ¬(LocallyPathConnectedSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic7 _ _ _ fact527 fact503 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact529 : ¬(ParacompactSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic1 _ _ fact519 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.KnasterRudinBouquet)))
theorem fact530 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic10 _ _ _ fact516 fact524 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact531 : ¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.KnasterRudinBouquet)
    :=
  propLogic51 _ _ _ _ fact499 fact528 fact530 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (h3 := h3))
theorem fact532 : ¬(TotallyDisconnectedSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic9 _ _ _ fact518 fact503 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact533 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic8 _ _ _ fact515 fact532 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact534 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterRudinBouquet) :=
  propLogic11 _ _ _ fact514 fact530 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact535 : ¬(TotallySeparatedSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic1 _ _ fact532 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.KnasterRudinBouquet)))
theorem fact536 : T25Space TopologyByExample.KnasterRudinBouquet :=
  propLogic4 _ _ fact521 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact537 : ¬(ZeroDimensionalSpace TopologyByExample.KnasterRudinBouquet) :=
  propLogic9 _ _ _ fact518 fact524 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.KnasterRudinBouquet)))
theorem fact538 : ¬(CompactSpace TopologyByExample.OmegaOne) :=
    TopologyByExample.OmegaOne.not_compactSpace
theorem fact539 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOne) :=
    TopologyByExample.OmegaOne.not_perfectlyNormalSpace
theorem fact540 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.OmegaOne) :=
  propLogic0 _ _ fact539 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact541 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OmegaOne) :=
  propLogic0 _ _ fact540 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact542 : ∃ o : LinearOrder TopologyByExample.OmegaOne, @OrderTopology
    TopologyByExample.OmegaOne _ o.toPreorder :=
    TopologyByExample.OmegaOne.exists_linearOrder_orderTopology
theorem fact543 : CompletelyNormalSpace TopologyByExample.OmegaOne := by
  infer_instance
theorem fact544 : T2Space TopologyByExample.OmegaOne := by
  infer_instance
theorem fact545 : WeaklyLocallyCompactSpace TopologyByExample.OmegaOne :=
    TopologyByExample.OmegaOne.instWeaklyLocallyCompactSpace
theorem fact546 : RegularSpace TopologyByExample.OmegaOne :=
  propLogic5 _ _ _ fact544 fact545 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact547 : CompletelyRegularSpace TopologyByExample.OmegaOne :=
  propLogic5 _ _ _ fact546 fact545 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact548 : T1Space TopologyByExample.OmegaOne :=
  propLogic3 _ _ fact544 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact549 : TopologyByExample.ScatteredSpace TopologyByExample.OmegaOne :=
    TopologyByExample.OmegaOne.scatteredSpace
theorem fact550 : ¬(TopologyByExample.FinitelyManyOrbitsSpace TopologyByExample.OmegaOne) :=
    TopologyByExample.omegaOne_not_finitelyManyOrbits
theorem fact551 : ¬(Subsingleton TopologyByExample.OmegaOne) :=
  propLogic1 _ _ fact550 (fun _ ↦ «conditional_rule.subsingleton-implies-finitely-many-orbits» (X
    := (TopologyByExample.OmegaOne)))
theorem fact552 : TopologyByExample.HasIsolatedPoint TopologyByExample.OmegaOne :=
  propLogic89 _ _ _ fact549 fact551 (fun _ h2 ↦
    «conditional_rule.scattered-no-isolated-point-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOne)) (h2 := h2))
theorem fact553 : ¬(PreconnectedSpace TopologyByExample.OmegaOne) :=
  propLogic85 _ _ _ _ fact548 fact552 fact551 (fun _ _ _ ↦
    «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact554 : ∀ s : Set TopologyByExample.OmegaOne, s.Countable → IsCompact (closure s) :=
    TopologyByExample.OmegaOne.omegaBounded
theorem fact555 : CountablyCompactSpace TopologyByExample.OmegaOne :=
  propLogic3 _ _ fact554 (fun h1 ↦ «conditional_rule.omega-bounded-implies-countably-compact» (X :=
    (TopologyByExample.OmegaOne)) (h1 := h1))
theorem fact556 : TopologyByExample.CountablyParacompactSpace TopologyByExample.OmegaOne :=
  propLogic4 _ _ fact555 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact557 : TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOne :=
  propLogic3 _ _ fact556 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact558 : ¬(DiscreteTopology TopologyByExample.OmegaOne) :=
  propLogic0 _ _ fact540 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact559 : T0Space TopologyByExample.OmegaOne :=
  propLogic4 _ _ fact549 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact560 : TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOne :=
  propLogic6 _ _ _ fact547 fact559 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact561 : ¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.OmegaOne) :=
  propLogic39 _ _ _ fact549 fact558 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact562 : TotallyDisconnectedSpace TopologyByExample.OmegaOne :=
  propLogic41 _ _ _ fact549 fact548 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact563 : ¬(LocallyConnectedSpace TopologyByExample.OmegaOne) :=
  propLogic39 _ _ _ fact562 fact558 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact564 : ¬(LocallyPathConnectedSpace TopologyByExample.OmegaOne) :=
  propLogic7 _ _ _ fact544 fact561 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact565 : NormalSpace TopologyByExample.OmegaOne :=
  propLogic4 _ _ fact543 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact566 : ¬(ParacompactSpace TopologyByExample.OmegaOne) :=
  propLogic10 _ _ _ fact555 fact538 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact567 : ¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.OmegaOne) :=
  propLogic1 _ _ fact553 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact568 : TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.OmegaOne :=
  propLogic4 _ _ fact562 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact569 : ZeroDimensionalSpace TopologyByExample.OmegaOne :=
  propLogic50 _ _ _ _ fact544 fact562 fact545 (fun _ _ _ ↦
    «conditional_rule.t2-totally-disconnected-weakly-locally-compact-implies-zero-dimensional» (X
    := (TopologyByExample.OmegaOne)))
theorem fact570 : TotallySeparatedSpace TopologyByExample.OmegaOne :=
  propLogic42 _ _ _ fact569 fact559 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact571 : T25Space TopologyByExample.OmegaOne :=
  propLogic36 _ _ _ fact559 fact546 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.OmegaOne)))
theorem fact572 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.not_biconnectedSpace
theorem fact573 : ¬(CompactSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.not_compactSpace
theorem fact574 : LocallyConnectedSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.locallyConnectedSpace
theorem fact575 : ¬(LocallyPathConnectedSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.not_locallyPathConnectedSpace
theorem fact576 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic8 _ _ _ fact574 fact575 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact577 : ¬(CompletelyNormalSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.not_completelyNormalSpace
theorem fact578 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.ultraconnectedSpace
theorem fact579 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
  propLogic3 _ _ fact578 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact580 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic1 _ _ fact573 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact581 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic2 _ _ _ fact579 fact580 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact582 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
  propLogic3 _ _ fact578 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact583 : PreconnectedSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
  propLogic3 _ _ fact582 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact584 : CountablyCompactSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.countablyCompactSpace
theorem fact585 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
  propLogic4 _ _ fact584 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact586 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
  propLogic3 _ _ fact585 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact587 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic9 _ _ _ fact574 fact575 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact588 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic0 _ _ fact587 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact589 : ¬(Subsingleton TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic1 _ _ fact572 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact590 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic12 _ _ _ fact579 fact589 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact591 : ¬(TopologyByExample.HasClosedPoint
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic7 _ _ _ fact578 fact573 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact592 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic1 _ _ fact577 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact593 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic0 _ _ fact592 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact594 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic10 _ _ _ fact584 fact573 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact595 : ¬(R0Space TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic7 _ _ _ fact578 fact580 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact596 : ¬(RegularSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic1 _ _ fact595 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact597 : TopologyByExample.ScatteredSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne
    := TopologyByExample.OmegaOneTailKhalimskyOmegaOne.scatteredSpace
theorem fact598 : T0Space TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.t0Space
theorem condition599 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := by
  have h1090 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne :=
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne.nonempty
  exact h1090
theorem fact600 : ¬(T1Space TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  have _h1091 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition599
  propLogic1 _ _ fact591 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact601 : ¬(T2Space TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic1 _ _ fact600 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact602 : ¬(TotallyDisconnectedSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic1 _ _ fact600 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact603 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic48 _ _ _ fact582 fact589 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact604 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic1 _ _ fact590 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact605 : ¬(T25Space TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic1 _ _ fact601 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))
theorem fact606 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.not_biconnectedSpace
theorem fact607 : ¬(CompactSpace TopologyByExample.OmegaOneTailKirchIndiscrete) :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.not_compactSpace
theorem fact608 : ¬(CompletelyNormalSpace TopologyByExample.OmegaOneTailKirchIndiscrete) :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.not_completelyNormalSpace
theorem fact609 : ¬(RegularSpace TopologyByExample.OmegaOneTailKirchIndiscrete) :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.not_regularSpace
theorem fact610 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic0 _ _ fact609 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact611 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.ultraconnectedSpace
theorem fact612 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete :=
  propLogic3 _ _ fact611 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact613 : PreconnectedSpace TopologyByExample.OmegaOneTailKirchIndiscrete :=
  propLogic3 _ _ fact612 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact614 : CountablyCompactSpace TopologyByExample.OmegaOneTailKirchIndiscrete :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.countablyCompactSpace
theorem fact615 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete :=
  propLogic4 _ _ fact614 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact616 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete :=
  propLogic3 _ _ fact615 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact617 : LocallyConnectedSpace TopologyByExample.OmegaOneTailKirchIndiscrete :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.locallyConnectedSpace
theorem fact618 : ¬(LocallyPathConnectedSpace TopologyByExample.OmegaOneTailKirchIndiscrete) :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.not_locallyPathConnectedSpace
theorem fact619 : NormalSpace TopologyByExample.OmegaOneTailKirchIndiscrete :=
  propLogic3 _ _ fact611 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact620 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic10 _ _ _ fact614 fact607 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact621 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic1 _ _ fact608 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact622 : ¬(T0Space TopologyByExample.OmegaOneTailKirchIndiscrete) :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.not_t0Space
theorem fact623 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic0 _ _ fact622 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact624 : ¬(T1Space TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic1 _ _ fact622 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact625 : ¬(TotallyDisconnectedSpace TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic1 _ _ fact624 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact626 : TopologyByExample.ArcConnectedSpace TopologyByExample.ContinuumCube :=
    TopologyByExample.ContinuumCube.arcConnectedSpace
theorem condition627 : Nontrivial TopologyByExample.ContinuumCube := by
  have h1126 : Nontrivial TopologyByExample.ContinuumCube := inferInstance
  exact h1126
theorem fact628 : TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)) :=
  have _h1127 : Nontrivial TopologyByExample.ContinuumCube := condition627
  propLogic18 _ _ fact626 («conditional_rule.open-extension-arc-connected» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact629 : CompactSpace (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))
    :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (TopologyByExample.ContinuumCube)))
theorem condition630 : Nonempty TopologyByExample.ContinuumCube := by
  have h1132 : Nonempty TopologyByExample.ContinuumCube := inferInstance
  exact h1132
theorem fact631 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  have _h1133 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact632 : ¬(CompletelyNormalSpace TopologyByExample.ContinuumCube) :=
    TopologyByExample.ContinuumCube.not_completelyNormalSpace
theorem fact633 : ¬(CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  propLogic13 _ _ fact632 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact634 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  have _h1138 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact635 : TopologyByExample.CountablyParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact636 : TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)) :=
  propLogic3 _ _ fact635 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))
theorem fact637 : ¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  have _h1145 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact638 : ¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  have _h1148 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact639 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact640 : TopologyByExample.LocallyArcConnectedSpace TopologyByExample.ContinuumCube :=
    TopologyByExample.ContinuumCube.locallyArcConnectedSpace
theorem fact641 : TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)) :=
  propLogic90 _ _ _ fact640 fact628 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact642 : LocallyPathConnectedSpace TopologyByExample.ContinuumCube :=
  propLogic4 _ _ fact640 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact643 : LocallyConnectedSpace TopologyByExample.ContinuumCube :=
  propLogic3 _ _ fact642 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact644 : LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)) :=
  propLogic14 _ _ fact643 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact645 : LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)) :=
  propLogic14 _ _ fact642 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact646 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  have _h1163 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact647 : NormalSpace (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.ContinuumCube)))
theorem fact648 : ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact649 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  have _h1170 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact650 : ¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  have _h1173 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact651 : CompactSpace TopologyByExample.ContinuumCube :=
    TopologyByExample.ContinuumCube.compactSpace
theorem fact652 : ¬(SeqCompactSpace TopologyByExample.ContinuumCube) :=
    TopologyByExample.ContinuumCube.not_seqCompactSpace
theorem fact653 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.ContinuumCube) :=
  propLogic11 _ _ _ fact651 fact652 (fun _ _ ↦
    «conditional_rule.compact-scattered-implies-sequentially-compact» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact654 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  propLogic13 _ _ fact653 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact655 : T2Space TopologyByExample.ContinuumCube := TopologyByExample.ContinuumCube.t2Space
theorem fact656 : T1Space TopologyByExample.ContinuumCube :=
  propLogic3 _ _ fact655 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact657 : T0Space TopologyByExample.ContinuumCube :=
  propLogic3 _ _ fact656 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact658 : T0Space (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)) :=
  propLogic14 _ _ fact657 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact659 : ¬(T1Space (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))) :=
  have _h1186 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (TopologyByExample.ContinuumCube)))
theorem fact660 : ¬(T2Space (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))) :=
  have _h1189 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (TopologyByExample.ContinuumCube)))
theorem fact661 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  have _h1192 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact662 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))) :=
  have _h1195 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact663 : ¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  have _h1198 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact664 : ¬(T25Space (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))) :=
  have _h1201 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact665 : ¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  have _h1204 : Nonempty TopologyByExample.ContinuumCube := condition630
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)))
theorem fact666 : TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic91 _ _ _ fact156 fact170
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem condition667 : Nonempty TopologyByExample.InterlockingInterval := by
  have h1209 : Nonempty TopologyByExample.InterlockingInterval := inferInstance
  exact h1209
theorem fact668 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1210 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact669 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.InterlockingInterval)
    := TopologyByExample.InterlockingInterval.not_ultraconnectedSpace
theorem fact670 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.InterlockingInterval) :=
  propLogic0 _ _ fact669 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-ultraconnected»
    (X := (TopologyByExample.InterlockingInterval)))
theorem fact671 : ¬(CompletelyNormalSpace TopologyByExample.InterlockingInterval) :=
  propLogic2 _ _ _ fact160 fact670 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact672 : ¬(CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  propLogic13 _ _ fact671 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact673 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1219 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact674 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact675 : TopologyByExample.CountablyParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact676 : TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic3 _ _ fact675 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))
theorem fact677 : ¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1228 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact678 : ¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1231 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact679 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact680 : ¬(TotallyDisconnectedSpace TopologyByExample.InterlockingInterval) :=
  propLogic1 _ _ fact169 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact681 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  propLogic62 _ _ fact680 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact682 : TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic90 _ _ _ fact158 fact666 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact683 : LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic14 _ _ fact161 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact684 : LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic14 _ _ fact165 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact685 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1246 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact686 : NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact687 : ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact688 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact689 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1255 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact690 : ¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1258 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact691 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.InterlockingInterval) :=
  propLogic0 _ _ fact167 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact692 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  propLogic13 _ _ fact691 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact693 : TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact694 : ¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  propLogic13 _ _ fact167 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact695 : ¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1269 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact696 : ¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1272 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact697 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1275 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact698 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) :=
  have _h1278 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact699 : ¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1281 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact700 : ¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1284 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact701 : ¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) :=
  have _h1287 : Nonempty TopologyByExample.InterlockingInterval := condition667
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.InterlockingInterval)))
theorem fact702 : TopologyByExample.ArcConnectedSpace TopologyByExample.WarsawCircle :=
    TopologyByExample.WarsawCircle.arcConnectedSpace
theorem fact703 : TopologyByExample.PathPreconnectedSpace TopologyByExample.WarsawCircle :=
  propLogic4 _ _ fact702 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact704 : ¬(ContractibleSpace TopologyByExample.WarsawCircle) :=
    TopologyByExample.PolishSpaces.warsawCircle_not_contractible
theorem condition705 : Nonempty TopologyByExample.WarsawCircle := by
  have h1294 : Nonempty TopologyByExample.WarsawCircle := inferInstance
  exact h1294
theorem fact706 : ¬(Subsingleton TopologyByExample.WarsawCircle) :=
  have _h1295 : Nonempty TopologyByExample.WarsawCircle := condition705
  propLogic1 _ _ fact704 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-contractible» (X
    := (TopologyByExample.WarsawCircle)))
theorem fact707 : ¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.WarsawCircle)
    :=
  propLogic48 _ _ _ fact703 fact706 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact708 : TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) :=
  propLogic56 _ _ _ fact702 fact707
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact709 : TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.WarsawCircle :=
    TopologyByExample.WarsawCircle.isCompletelyMetrizableSpace
theorem fact710 : TopologicalSpace.MetrizableSpace TopologyByExample.WarsawCircle :=
  propLogic4 _ _ fact709 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact711 : PerfectlyNormalSpace TopologyByExample.WarsawCircle :=
  propLogic4 _ _ fact710 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact712 : CompletelyNormalSpace TopologyByExample.WarsawCircle :=
  propLogic3 _ _ fact711 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.WarsawCircle)))
theorem fact713 : CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) :=
  propLogic26 _ _ fact712 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact714 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact715 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact716 : TopologyByExample.FixedPointProperty TopologyByExample.WarsawCircle :=
    TopologyByExample.PolishSpaces.warsawCircle_fixedPointProperty
theorem fact717 : PreconnectedSpace TopologyByExample.WarsawCircle :=
  propLogic3 _ _ fact716 (fun _ ↦ «conditional_rule.fixed-point-property-implies-connected» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact718 : ¬(LocallyConnectedSpace TopologyByExample.WarsawCircle) :=
    TopologyByExample.WarsawCircle.not_locallyConnectedSpace
theorem fact719 : ¬(DiscreteTopology TopologyByExample.WarsawCircle) :=
  propLogic0 _ _ fact718 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact720 : ¬(TotallyDisconnectedSpace TopologyByExample.WarsawCircle) :=
  propLogic9 _ _ _ fact717 fact719 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact721 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) :=
  propLogic62 _ _ fact720 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact722 : ¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) :=
  propLogic23 _ _ fact718 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact723 : NormalSpace (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.WarsawCircle)))
theorem fact724 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact725 : T2Space TopologyByExample.WarsawCircle :=
  propLogic4 _ _ fact710 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact726 : T1Space TopologyByExample.WarsawCircle :=
  propLogic3 _ _ fact725 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact727 : T0Space TopologyByExample.WarsawCircle :=
  propLogic3 _ _ fact726 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact728 : T0Space (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) :=
  propLogic26 _ _ fact727 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact729 : TopologyByExample.ArcConnectedSpace TopologyByExample.OverlappingInterval :=
    TopologyByExample.OverlappingInterval.arcConnectedSpace
theorem fact730 : TopologyByExample.LocallyArcConnectedSpace TopologyByExample.OverlappingInterval
    := TopologyByExample.OverlappingInterval.locallyArcConnectedSpace
theorem fact731 : SecondCountableTopology TopologyByExample.OverlappingInterval :=
    TopologyByExample.OverlappingInterval.instSecondCountableTopology
theorem fact732 : ¬(Countable TopologyByExample.OverlappingInterval) :=
    TopologyByExample.OverlappingInterval.not_countable
theorem fact733 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.OverlappingInterval) :=
  propLogic7 _ _ _ fact731 fact732 (fun _ _ ↦
    «conditional_rule.scattered-second-countable-implies-countable» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact734 : ¬(DiscreteTopology TopologyByExample.OverlappingInterval) :=
  propLogic0 _ _ fact733 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact735 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.OverlappingInterval) :=
  propLogic38 _ _ _ fact730 fact734 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact736 : CompactSpace TopologyByExample.OverlappingInterval :=
    TopologyByExample.OverlappingInterval.instCompactSpace
theorem fact737 : ¬(R0Space TopologyByExample.OverlappingInterval) :=
    TopologyByExample.OverlappingInterval.not_r0Space
theorem fact738 : ¬(RegularSpace TopologyByExample.OverlappingInterval) :=
  propLogic1 _ _ fact737 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact739 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.OverlappingInterval) :=
  propLogic0 _ _ fact738 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact740 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OverlappingInterval) :=
  propLogic0 _ _ fact739 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact741 : PreirreducibleSpace TopologyByExample.OverlappingInterval :=
    TopologyByExample.OverlappingInterval.instPreirreducibleSpace
theorem fact742 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.OverlappingInterval)
    := TopologyByExample.OverlappingInterval.not_ultraconnectedSpace
theorem fact743 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.OverlappingInterval) :=
  propLogic0 _ _ fact742 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-ultraconnected»
    (X := (TopologyByExample.OverlappingInterval)))
theorem fact744 : ¬(CompletelyNormalSpace TopologyByExample.OverlappingInterval) :=
  propLogic2 _ _ _ fact741 fact743 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact745 : ¬(CompletelyRegularSpace TopologyByExample.OverlappingInterval) :=
  propLogic0 _ _ fact738 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact746 : TopologyByExample.PathPreconnectedSpace TopologyByExample.OverlappingInterval :=
  propLogic4 _ _ fact729 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact747 : PreconnectedSpace TopologyByExample.OverlappingInterval :=
  propLogic3 _ _ fact746 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact748 : CountablyCompactSpace TopologyByExample.OverlappingInterval :=
  propLogic4 _ _ fact736 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact749 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OverlappingInterval :=
  propLogic4 _ _ fact748 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact750 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OverlappingInterval :=
  propLogic3 _ _ fact749 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact751 : ¬(Finite TopologyByExample.OverlappingInterval) :=
  propLogic1 _ _ fact732 (fun _ ↦ «conditional_rule.finite-implies-countable» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact752 : TopologyByExample.StronglyConnectedSpace TopologyByExample.OverlappingInterval :=
  propLogic4 _ _ fact741 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (TopologyByExample.OverlappingInterval)))
theorem fact753 : ¬(Subsingleton TopologyByExample.OverlappingInterval) :=
  propLogic1 _ _ fact751 (fun _ ↦ «conditional_rule.subsingleton-implies-finite» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact754 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OverlappingInterval) :=
  propLogic12 _ _ _ fact752 fact753 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact755 : T0Space TopologyByExample.OverlappingInterval :=
    TopologyByExample.OverlappingInterval.instT0Space
theorem condition756 : Nonempty TopologyByExample.OverlappingInterval := by
  have h1370 : Nonempty TopologyByExample.OverlappingInterval := inferInstance
  exact h1370
theorem fact757 : TopologyByExample.HasClosedPoint TopologyByExample.OverlappingInterval :=
  have _h1371 : Nonempty TopologyByExample.OverlappingInterval := condition756
  propLogic6 _ _ _ fact736 fact755 (fun _ _ ↦
    «conditional_rule.compact-t0-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact758 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.OverlappingInterval) :=
  propLogic1 _ _ fact735 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact759 : LocallyConnectedSpace TopologyByExample.OverlappingInterval :=
  propLogic4 _ _ fact741 (fun _ ↦ «conditional_rule.open-sets-meet-locally-connected» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact760 : LocallyPathConnectedSpace TopologyByExample.OverlappingInterval :=
  propLogic4 _ _ fact730 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact761 : ¬(NormalSpace TopologyByExample.OverlappingInterval) :=
  propLogic8 _ _ _ fact752 fact742 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact762 : ParacompactSpace TopologyByExample.OverlappingInterval :=
  propLogic4 _ _ fact736 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact763 : ¬(PerfectlyNormalSpace TopologyByExample.OverlappingInterval) :=
  propLogic0 _ _ fact737 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact764 : ¬(T1Space TopologyByExample.OverlappingInterval) :=
  propLogic1 _ _ fact737 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact765 : ¬(T2Space TopologyByExample.OverlappingInterval) :=
  propLogic1 _ _ fact764 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact766 : ¬(TotallyDisconnectedSpace TopologyByExample.OverlappingInterval) :=
  propLogic1 _ _ fact764 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact767 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OverlappingInterval) :=
  propLogic1 _ _ fact764 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact768 : ¬(TotallySeparatedSpace TopologyByExample.OverlappingInterval) :=
  propLogic1 _ _ fact765 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact769 : ¬(T25Space TopologyByExample.OverlappingInterval) :=
  propLogic1 _ _ fact765 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact770 : ¬(ZeroDimensionalSpace TopologyByExample.OverlappingInterval) :=
  propLogic9 _ _ _ fact759 fact763 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.OverlappingInterval)))
theorem fact771 : T2Space TopologyByExample.RudinBernsteinSpace := inferInstance
theorem fact772 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RudinBernsteinSpace) :=
    TopologyByExample.RudinBernsteinSpace.not_countablyMetacompactSpace
theorem fact773 : ¬(TopologyByExample.MetacompactSpace TopologyByExample.RudinBernsteinSpace) :=
  propLogic1 _ _ fact772 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (TopologyByExample.RudinBernsteinSpace)))
theorem fact774 : ¬(SigmaCompactSpace TopologyByExample.RudinBernsteinSpace) :=
  propLogic39 _ _ _ fact771 fact773 (fun _ _ ↦
    «conditional_rule.sigma-compact-t2-implies-metacompact» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact775 : ¬(CompactSpace TopologyByExample.RudinBernsteinSpace) :=
  propLogic0 _ _ fact774 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact776 : ¬(CompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic23 _ _ fact775 («conditional_rule.pathless-cone-compact» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact777 : ¬(CompletelyNormalSpace TopologyByExample.RudinBernsteinSpace) :=
    TopologyByExample.RudinBernsteinSpace.not_completelyNormalSpace
theorem fact778 : ¬(PerfectlyNormalSpace TopologyByExample.RudinBernsteinSpace) :=
  propLogic1 _ _ fact777 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.RudinBernsteinSpace)))
theorem fact779 : ¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic28 _ _ fact778 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact780 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic0 _ _ fact779 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
theorem fact781 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic0 _ _ fact780 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
theorem fact782 : ¬(CompletelyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic28 _ _ fact777 («conditional_rule.pathless-cone-completely-normal-reflection» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact783 : NormalSpace TopologyByExample.RudinBernsteinSpace := inferInstance
theorem fact784 : T1Space TopologyByExample.RudinBernsteinSpace :=
  propLogic3 _ _ fact771 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact785 : R0Space TopologyByExample.RudinBernsteinSpace :=
  propLogic3 _ _ fact784 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact786 : CompletelyRegularSpace TopologyByExample.RudinBernsteinSpace :=
  propLogic5 _ _ _ fact783 fact785 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact787 : CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)) :=
  propLogic3 _ _ fact786 (fun _ ↦ «conditional_rule.pathless-cone-completely-regular» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact788 : PreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact789 : ¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic28 _ _ fact772 («conditional_rule.pathless-cone-countably-metacompact-reflection» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact790 : ¬(WeaklyLocallyCompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic32 _ _ fact775 («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact791 : ¬(DiscreteTopology (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic0 _ _ fact790 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
theorem fact792 : T0Space TopologyByExample.RudinBernsteinSpace :=
  propLogic3 _ _ fact784 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact793 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RudinBernsteinSpace :=
  propLogic6 _ _ _ fact786 fact792 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact794 : TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)) :=
  propLogic64 _ _ fact793 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact795 : TopologyByExample.HasClosedPoint (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)) :=
  propLogic25 _ («conditional_rule.pathless-cone-has-closed-point» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact796 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RudinBernsteinSpace := inferInstance
theorem fact797 : TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)) :=
  propLogic3 _ _ fact796 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact798 : ¬(LocallyPathConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic7 _ _ _ fact797 fact791 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
theorem fact799 : ¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic0 _ _ fact798 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
theorem fact800 : LocallyConnectedSpace TopologyByExample.RudinBernsteinSpace := inferInstance
theorem fact801 : LocallyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)) :=
  propLogic33 _ _ fact800 («conditional_rule.pathless-cone-locally-connected» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact802 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.RudinBernsteinSpace) :=
  propLogic1 _ _ fact772 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact803 : ¬(NormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic32 _ _ fact802 («conditional_rule.pathless-cone-normal-reflection» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact804 : ¬(ParacompactSpace TopologyByExample.RudinBernsteinSpace) :=
  propLogic1 _ _ fact802 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.RudinBernsteinSpace)))
theorem fact805 : ¬(ParacompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic23 _ _ fact804 («conditional_rule.pathless-cone-paracompact» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact806 : ¬(CountablyCompactSpace TopologyByExample.RudinBernsteinSpace) :=
  propLogic0 _ _ fact802 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact807 : ¬(∀ s : Set TopologyByExample.RudinBernsteinSpace, s.Infinite → ∃ x, AccPt x (𝓟
    s)) :=
  propLogic7 _ _ _ fact784 fact806 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.RudinBernsteinSpace)) (h2 := h2))
theorem fact808 : ¬(TopologyByExample.PseudocompactSpace TopologyByExample.RudinBernsteinSpace) :=
  propLogic27 _ _ _ fact783 fact807 (fun _ _ ↦
    «conditional_rule.normal-pseudocompact-implies-limit-point-compact» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact809 : ¬(TopologyByExample.PseudocompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic28 _ _ fact808 («conditional_rule.pathless-cone-pseudocompact-reflection» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact810 : RegularSpace TopologyByExample.RudinBernsteinSpace :=
  propLogic4 _ _ fact786 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact811 : RegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)) :=
  propLogic64 _ _ fact810 («conditional_rule.pathless-cone-regular» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact812 : ¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic1 _ _ fact809 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
theorem fact813 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic92 _ _ _ _ fact788 fact801 fact812 (fun _ _ _ ↦
    «conditional_rule.connected-locally-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
theorem fact814 : T0Space (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))
    :=
  propLogic64 _ _ fact792 («conditional_rule.pathless-cone-t0» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact815 : T1Space (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))
    :=
  propLogic64 _ _ fact784 («conditional_rule.pathless-cone-t1» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact816 : T2Space (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))
    :=
  propLogic3 _ _ fact771 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact817 : ¬(TotallyDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic9 _ _ _ fact788 fact791 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
theorem fact818 : ¬(TotallySeparatedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic1 _ _ fact817 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
theorem fact819 : T25Space TopologyByExample.RudinBernsteinSpace :=
  propLogic4 _ _ fact793 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact820 : T25Space (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)) :=
  propLogic64 _ _ fact819 («conditional_rule.pathless-cone-urysohn» (X :=
    (TopologyByExample.RudinBernsteinSpace)))
theorem fact821 : ¬(ZeroDimensionalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) :=
  propLogic9 _ _ _ fact801 fact779 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
theorem condition822 : Nonempty (ℕ → Bool) := by
  have h1490 : Nonempty (ℕ → Bool) := inferInstance
  exact h1490
theorem condition823 : Nonempty TopologyByExample.OmegaOne := by
  have h1492 : Nonempty TopologyByExample.OmegaOne := inferInstance
  exact h1492
theorem fact824 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))) :=
  have _h1491 : Nonempty (ℕ → Bool) := condition822
  have _h1493 : Nonempty TopologyByExample.OmegaOne := condition823
  propLogic93 _ _ _ fact541 («conditional_rule.product-completely-metrizable» (X := (ℕ → Bool)) (Y
    := (TopologyByExample.OmegaOne)))
theorem fact825 : DiscreteTopology Bool :=
  (by
    let X := Bool
    exact (inferInstance))
theorem fact826 : TopologicalSpace.MetrizableSpace Bool :=
  propLogic4 _ _ fact825 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (Bool)))
theorem fact827 : T2Space Bool :=
  propLogic4 _ _ fact826 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (Bool)))
theorem fact828 : T1Space Bool :=
  propLogic3 _ _ fact827 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (Bool)))
theorem fact829 : T1Space (ℕ → Bool) :=
  propLogic14 _ _ fact828 («conditional_rule.countable-power-t1» (X := (Bool)))
theorem fact830 : TopologyByExample.EmbeddableInRealLine Bool :=
    TopologyByExample.PolishSpaces.bool_embeddableInRealLine
theorem fact831 : SecondCountableTopology Bool :=
  propLogic4 _ _ fact830 (fun _ ↦
    «conditional_rule.embeddable-in-real-line-implies-second-countable» (X := (Bool)))
theorem fact832 : FirstCountableTopology Bool :=
  propLogic3 _ _ fact831 (fun _ ↦ «conditional_rule.second-countable-implies-first-countable» (X :=
    (Bool)))
theorem fact833 : FirstCountableTopology (ℕ → Bool) :=
  propLogic14 _ _ fact832 («conditional_rule.countable-power-first-countable» (X := (Bool)))
theorem fact834 : ¬(Subsingleton Bool) :=
  have h1513 : Nontrivial Bool := inferInstance
  let : Nontrivial Bool := h1513
  (by
    let X := Bool
    let h_nontrivial := h1513
    exact (not_subsingleton X))
theorem fact835 : ¬(DiscreteTopology (ℕ → Bool)) :=
  propLogic16 _ _ fact834 («conditional_rule.countable-power-discrete» (X := (Bool)))
theorem fact836 : ¬(CompletelyNormalSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne))) :=
  propLogic94 _ _ _ _ _ _ _ _ _ fact539 fact829 fact833 fact835
    («conditional_rule.product-first-countable-not-completely-normal» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))
theorem fact837 : ZeroDimensionalSpace Bool :=
  propLogic4 _ _ fact825 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (Bool)))
theorem fact838 : CompletelyRegularSpace Bool :=
  propLogic3 _ _ fact837 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (Bool)))
theorem fact839 : CompletelyRegularSpace (ℕ → Bool) :=
  propLogic14 _ _ fact838 («conditional_rule.countable-power-completely-regular» (X := (Bool)))
theorem fact840 : CompletelyRegularSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne)) :=
  propLogic49 _ _ _ fact839 fact547 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))
theorem fact841 : Finite Bool :=
  have h1528 : Finite Bool := inferInstance
  let : Finite Bool := h1528
  (by
    let X := Bool
    let h_finite := h1528
    exact (inferInstance))
theorem fact842 : CompactSpace Bool :=
  propLogic3 _ _ fact841 (fun _ ↦ «conditional_rule.finite-implies-compact» (X := (Bool)))
theorem fact843 : CompactSpace (ℕ → Bool) :=
  propLogic14 _ _ fact842 («conditional_rule.countable-power-compact» (X := (Bool)))
theorem fact844 : TopologyByExample.CountablyMetacompactSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)) :=
  propLogic95 _ _ _ _ _ fact843 fact557
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))
theorem fact845 : TopologyByExample.StronglyTwoHomogeneousSpace Bool :=
  propLogic4 _ _ fact825 (fun _ ↦ «conditional_rule.discrete-implies-strongly-2-homogeneous» (X :=
    (Bool)))
theorem fact846 : ¬(PreconnectedSpace Bool) :=
  propLogic12 _ _ _ fact825 fact834 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X := (Bool)))
theorem fact847 : TotallySeparatedSpace Bool :=
  propLogic17 _ _ _ fact845 fact846 (fun _ h2 ↦
    «conditional_rule.strongly-2-homogeneous-not-connected-implies-totally-separated» (X := (Bool))
    (h2 := h2))
theorem fact848 : TopologyByExample.FunctionallyHausdorffSpace Bool :=
  propLogic3 _ _ fact847 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (Bool)))
theorem fact849 : TopologyByExample.FunctionallyHausdorffSpace (ℕ → Bool) :=
  propLogic14 _ _ fact848 («conditional_rule.countable-power-functionally-hausdorff» (X := (Bool)))
theorem fact850 : TopologyByExample.FunctionallyHausdorffSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)) :=
  propLogic49 _ _ _ fact849 fact560 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))
theorem fact851 : ¬(TopologicalSpace.MetrizableSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne))) :=
  have _h1545 : Nonempty (ℕ → Bool) := condition822
  have _h1546 : Nonempty TopologyByExample.OmegaOne := condition823
  propLogic93 _ _ _ fact540 («conditional_rule.product-metrizable» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))
theorem fact852 : RegularSpace Bool :=
  propLogic4 _ _ fact826 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (Bool)))
theorem fact853 : RegularSpace (ℕ → Bool) :=
  propLogic14 _ _ fact852 («conditional_rule.countable-power-regular» (X := (Bool)))
theorem fact854 : SecondCountableTopology (ℕ → Bool) :=
  propLogic14 _ _ fact831 («conditional_rule.countable-power-second-countable» (X := (Bool)))
theorem fact855 : NormalSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne)) :=
  propLogic96 _ _ _ _ _ _ _ _ _ _ _ fact843 fact853 fact854 fact565 fact556
    («conditional_rule.product-normal-compact-regular-second-countable» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))
theorem fact856 : ¬(ParacompactSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne))) :=
  have _h1557 : Nonempty (ℕ → Bool) := condition822
  propLogic28 _ _ fact566 («conditional_rule.product-paracompact-second-factor» (X := (ℕ → Bool))
    (Y := (TopologyByExample.OmegaOne)))
theorem fact857 : ¬(PerfectlyNormalSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne))) :=
  have _h1560 : Nonempty (ℕ → Bool) := condition822
  propLogic28 _ _ fact539 («conditional_rule.product-perfectly-normal-second-factor» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.OmegaOne)))
theorem fact858 : RegularSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne)) :=
  propLogic49 _ _ _ fact853 fact546 (fun _ _ ↦ «conditional_rule.product-regular.forward» (X := (ℕ
    → Bool)) (Y := (TopologyByExample.OmegaOne)))
theorem fact859 : TopologyByExample.ScatteredSpace Bool :=
  propLogic4 _ _ fact825 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X := (Bool)))
theorem fact860 : T0Space Bool :=
  propLogic4 _ _ fact859 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (Bool)))
theorem fact861 : T0Space (ℕ → Bool) :=
  propLogic14 _ _ fact860 («conditional_rule.countable-power-t0» (X := (Bool)))
theorem fact862 : T0Space ((ℕ → Bool) × (TopologyByExample.OmegaOne)) :=
  propLogic49 _ _ _ fact861 fact559 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.OmegaOne)))
theorem fact863 : T1Space ((ℕ → Bool) × (TopologyByExample.OmegaOne)) :=
  propLogic49 _ _ _ fact829 fact548 (fun _ _ ↦ «conditional_rule.product-t1.forward» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.OmegaOne)))
theorem fact864 : T2Space (ℕ → Bool) :=
  propLogic14 _ _ fact827 («conditional_rule.countable-power-t2» (X := (Bool)))
theorem fact865 : T2Space ((ℕ → Bool) × (TopologyByExample.OmegaOne)) :=
  propLogic49 _ _ _ fact864 fact544 (fun _ _ ↦ «conditional_rule.product-t2.forward» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.OmegaOne)))
theorem fact866 : TopologyByExample.CountableDenseHomogeneousSpace Bool :=
  propLogic3 _ _ fact825 (fun _ ↦ «conditional_rule.discrete-implies-countable-dense-homogeneous»
    (X := (Bool)))
theorem fact867 : TotallyDisconnectedSpace Bool :=
  propLogic21 _ _ _ _ fact842 fact830 fact866 (fun _ _ _ ↦
    «conditional_rule.compact-embeddable-in-real-line-cdh-implies-td» (X := (Bool)))
theorem fact868 : TotallyDisconnectedSpace (ℕ → Bool) :=
  propLogic14 _ _ fact867 («conditional_rule.countable-power-totally-disconnected» (X := (Bool)))
theorem fact869 : TotallyDisconnectedSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne)) :=
  propLogic49 _ _ _ fact868 fact562 (fun _ _ ↦
    «conditional_rule.product-totally-disconnected.forward» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))
theorem fact870 : TopologyByExample.TotallyPathDisconnectedSpace Bool :=
  propLogic4 _ _ fact867 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (Bool)))
theorem fact871 : TopologyByExample.TotallyPathDisconnectedSpace (ℕ → Bool) :=
  propLogic14 _ _ fact870 («conditional_rule.countable-power-totally-path-disconnected» (X :=
    (Bool)))
theorem fact872 : TopologyByExample.TotallyPathDisconnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)) :=
  propLogic49 _ _ _ fact871 fact568 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))
theorem fact873 : TotallySeparatedSpace (ℕ → Bool) :=
  propLogic14 _ _ fact847 («conditional_rule.countable-power-totally-separated» (X := (Bool)))
theorem fact874 : TotallySeparatedSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne)) :=
  propLogic49 _ _ _ fact873 fact570 (fun _ _ ↦ «conditional_rule.product-totally-separated.forward»
    (X := (ℕ → Bool)) (Y := (TopologyByExample.OmegaOne)))
theorem fact875 : T25Space Bool :=
  propLogic4 _ _ fact847 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (Bool)))
theorem fact876 : T25Space (ℕ → Bool) :=
  propLogic14 _ _ fact875 («conditional_rule.countable-power-urysohn» (X := (Bool)))
theorem fact877 : T25Space ((ℕ → Bool) × (TopologyByExample.OmegaOne)) :=
  propLogic49 _ _ _ fact876 fact571 (fun _ _ ↦ «conditional_rule.product-urysohn.forward» (X := (ℕ
    → Bool)) (Y := (TopologyByExample.OmegaOne)))
theorem fact878 : TopologyByExample.ArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ×
    (ℝ)) :=
  propLogic5 _ _ _ fact314 fact78 (fun _ _ ↦ «conditional_rule.product-arc-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem condition879 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h1605 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h1605
theorem fact880 : ¬(CompactSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))) :=
  have _h1606 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition879
  have _h1607 : Nonempty ℝ := condition35
  propLogic97 _ _ _ fact37 («conditional_rule.product-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact881 : FirstCountableTopology ℝ :=
  propLogic3 _ _ fact139 (fun _ ↦ «conditional_rule.second-countable-implies-first-countable» (X :=
    (ℝ)))
theorem fact882 : ¬(CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))) :=
  propLogic98 _ _ _ _ _ _ _ _ _ fact350 fact67 fact881 fact191
    («conditional_rule.product-first-countable-not-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact883 : CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)) :=
  propLogic5 _ _ _ fact328 fact130 (fun _ _ ↦ «conditional_rule.product-completely-regular.forward»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact884 : PreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)) :=
  propLogic5 _ _ _ fact334 fact182 (fun _ _ ↦ «conditional_rule.product-connected.forward» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact885 : TopologyByExample.CountablyMetacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)) :=
  propLogic99 _ _ _ _ _ fact317 fact188
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact886 : TopologyByExample.HasClosedPoint ((OnePoint TopologyByExample.OpenLongRay) ×
    (ℝ)) :=
  propLogic5 _ _ _ fact313 fact68 (fun _ _ ↦ «conditional_rule.product-has-closed-point» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact887 : LocallyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)) :=
  propLogic5 _ _ _ fact319 fact207 (fun _ _ ↦ «conditional_rule.product-locally-connected.forward»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact888 : ¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))) :=
  have _h1624 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition879
  have _h1625 : Nonempty ℝ := condition35
  propLogic100 _ _ _ fact321 («conditional_rule.product-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact889 : ParacompactSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)) :=
  propLogic101 _ _ _ fact317 fact221 («conditional_rule.product-compact-paracompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact890 : T2Space (OnePoint TopologyByExample.OpenLongRay) :=
  propLogic34 _ _ _ fact309 fact325 («conditional_rule.one-point-compactification-t2» (X :=
    (TopologyByExample.OpenLongRay)))
theorem fact891 : T2Space ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)) :=
  propLogic5 _ _ _ fact890 fact44 (fun _ _ ↦ «conditional_rule.product-t2.forward» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact892 : NormalSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)) :=
  propLogic5 _ _ _ fact889 fact891 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))
theorem fact893 : TopologyByExample.PathPreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)) :=
  propLogic5 _ _ _ fact357 fact181 (fun _ _ ↦ «conditional_rule.product-path-connected.forward» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact894 : ¬(PerfectlyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))) :=
  have _h1638 : Nonempty ℝ := condition35
  propLogic28 _ _ fact350 («conditional_rule.product-perfectly-normal-first-factor» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact895 : RegularSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)) :=
  propLogic5 _ _ _ fact359 fact131 (fun _ _ ↦ «conditional_rule.product-regular.forward» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))
theorem fact896 : TopologyByExample.ArcConnectedSpace TopologyByExample.RadialPlane :=
    TopologyByExample.ArcExampleCoverage.radialPlane_arc
theorem fact897 : TopologyByExample.PathPreconnectedSpace TopologyByExample.RadialPlane :=
  propLogic4 _ _ fact896 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact898 : ¬(TopologyByExample.PseudocompactSpace TopologyByExample.RadialPlane) :=
    TopologyByExample.RadialPlane.not_pseudocompactSpace
theorem fact899 : ¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.RadialPlane) :=
  propLogic1 _ _ fact898 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact900 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.RadialPlane) :=
  propLogic8 _ _ _ fact897 fact899 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact901 : ∃ s : Set TopologyByExample.RadialPlane, IsClosed s ∧ IsDiscrete s ∧
    Cardinal.continuum ≤ Cardinal.mk s :=
    TopologyByExample.RadialPlane.exists_closed_discrete_continuum_le
theorem fact902 : ¬(CountablyCompactSpace TopologyByExample.RadialPlane) :=
  propLogic0 _ _ fact898 (fun _ ↦ «conditional_rule.countably-compact-implies-pseudocompact» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact903 : ¬(CompactSpace TopologyByExample.RadialPlane) :=
  propLogic0 _ _ fact902 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact904 : ¬(TopologyByExample.SemiregularSpace TopologyByExample.RadialPlane) :=
    TopologyByExample.RadialPlane.not_semiregularSpace
theorem fact905 : ¬(RegularSpace TopologyByExample.RadialPlane) :=
  propLogic0 _ _ fact904 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact906 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.RadialPlane) :=
  propLogic0 _ _ fact905 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact907 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.RadialPlane) :=
  propLogic0 _ _ fact906 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact908 : TopologicalSpace.SeparableSpace TopologyByExample.RadialPlane :=
    TopologyByExample.RadialPlane.separableSpace
theorem fact909 : ¬(NormalSpace TopologyByExample.RadialPlane) :=
  propLogic102 _ _ _ fact908 fact901 (fun _ h2 ↦ «conditional_rule.jones-lemma-implies-not-normal»
    (X := (TopologyByExample.RadialPlane)) (h2 := h2))
theorem fact910 : ¬(CompletelyNormalSpace TopologyByExample.RadialPlane) :=
  propLogic0 _ _ fact909 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact911 : ¬(CompletelyRegularSpace TopologyByExample.RadialPlane) :=
  propLogic0 _ _ fact905 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact912 : PreconnectedSpace TopologyByExample.RadialPlane :=
  propLogic3 _ _ fact897 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact913 : ¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.RadialPlane) :=
    TopologyByExample.RadialPlane.not_countablyMetacompactSpace
theorem fact914 : ¬(TopologyByExample.CountablyParacompactSpace TopologyByExample.RadialPlane) :=
  propLogic1 _ _ fact913 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact915 : ¬(DiscreteTopology TopologyByExample.RadialPlane) :=
  propLogic0 _ _ fact906 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact916 : TopologyByExample.SubmetrizableSpace TopologyByExample.RadialPlane :=
    TopologyByExample.RadialPlane.submetrizableSpace
theorem fact917 : TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.RadialPlane :=
  propLogic3 _ _ fact916 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.RadialPlane)))
theorem fact918 : T25Space TopologyByExample.RadialPlane :=
  propLogic4 _ _ fact917 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact919 : T2Space TopologyByExample.RadialPlane :=
  propLogic3 _ _ fact918 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact920 : T1Space TopologyByExample.RadialPlane :=
  propLogic3 _ _ fact919 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.RadialPlane)))
theorem condition921 : Nonempty TopologyByExample.RadialPlane := by
  have h1679 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h1679
theorem fact922 : TopologyByExample.HasClosedPoint TopologyByExample.RadialPlane :=
  have _h1680 : Nonempty TopologyByExample.RadialPlane := condition921
  propLogic3 _ _ fact920 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact923 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.RadialPlane) :=
  propLogic1 _ _ fact900 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact924 : TopologyByExample.LocallyArcConnectedSpace TopologyByExample.RadialPlane :=
    TopologyByExample.RadialPlane.locallyArcConnectedSpace
theorem fact925 : LocallyPathConnectedSpace TopologyByExample.RadialPlane :=
  propLogic4 _ _ fact924 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact926 : LocallyConnectedSpace TopologyByExample.RadialPlane :=
  propLogic3 _ _ fact925 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact927 : ¬(ParacompactSpace TopologyByExample.RadialPlane) :=
  propLogic1 _ _ fact914 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.RadialPlane)))
theorem fact928 : ¬(PerfectlyNormalSpace TopologyByExample.RadialPlane) :=
  propLogic1 _ _ fact914 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.RadialPlane)))
theorem fact929 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.RadialPlane) :=
  propLogic11 _ _ _ fact897 fact899 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact930 : ¬(Subsingleton TopologyByExample.RadialPlane) :=
  propLogic1 _ _ fact900 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact931 : T0Space TopologyByExample.RadialPlane :=
  propLogic3 _ _ fact920 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact932 : ¬(TotallyDisconnectedSpace TopologyByExample.RadialPlane) :=
  propLogic9 _ _ _ fact912 fact915 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact933 : ¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.RadialPlane) :=
  propLogic10 _ _ _ fact925 fact915 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.RadialPlane)))
theorem fact934 : ¬(TotallySeparatedSpace TopologyByExample.RadialPlane) :=
  propLogic1 _ _ fact932 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.RadialPlane)))
theorem fact935 : ¬(ZeroDimensionalSpace TopologyByExample.RadialPlane) :=
  propLogic1 _ _ fact911 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.RadialPlane)))
theorem fact936 : TopologyByExample.ArcConnectedSpace (Topology.WithUpper ℝ) :=
    TopologyByExample.RightRayArcs.arc
theorem fact937 : ¬(CountablyCompactSpace (Topology.WithUpper ℝ)) :=
  have h1708 : Nontrivial ℝ := inferInstance
  let : Nontrivial ℝ := h1708
  have h1709 : Nonempty ℝ := (by
    let X := ℝ
    let h_nontrivial := h1708
    exact (inferInstance))
  let : Nonempty ℝ := h1709
  have h1710 : NoMinOrder ℝ := inferInstance
  let : NoMinOrder ℝ := h1710
  have h1711 : ∃ f : ℝ → ℝ, StrictMono f := ⟨id, strictMono_id⟩
  have h1712 : ∃ s : Set ℝ, s.Countable ∧ ∀ x, ∃ y ∈ s, y ≤ x := (by
    let X := ℝ
    let h_nontrivial := h1708
    let h_nonempty := h1709
    let h_no_bot := h1710
    let h_embeds_in_reals := h1711
    exact TopologyByExample.RightOrderTopologies.countableCoinitial_of_embeds h_embeds_in_reals)
  (by
    let X := ℝ
    let h_nontrivial := h1708
    let h_nonempty := h1709
    let h_no_bot := h1710
    let h_embeds_in_reals := h1711
    let h_countable_coinitial := h1712
    exact (TopologyByExample.RightOrderTopologies.not_countablyCompactSpace h_countable_coinitial))
theorem fact938 : ¬(CompactSpace (Topology.WithUpper ℝ)) :=
  propLogic0 _ _ fact937 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (Topology.WithUpper ℝ)))
theorem fact939 : ¬(TopologyByExample.CompactOpenHomeoGroup (Topology.WithUpper ℝ)) :=
    TopologyByExample.HomeoGroups.rightOrderReal_not_compactOpenHomeoGroup
theorem fact940 : TopologyByExample.HereditarilyConnectedSpace (Topology.WithUpper ℝ) :=
  (by
    let X := ℝ
    exact (TopologyByExample.RightOrderTopologies.hereditarilyConnectedSpace))
theorem fact941 : CompletelyNormalSpace (Topology.WithUpper ℝ) :=
  propLogic3 _ _ fact940 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X := (Topology.WithUpper
    ℝ)))
theorem fact942 : TopologyByExample.PathPreconnectedSpace (Topology.WithUpper ℝ) :=
  propLogic4 _ _ fact936 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (Topology.WithUpper ℝ)))
theorem fact943 : PreconnectedSpace (Topology.WithUpper ℝ) :=
  propLogic3 _ _ fact942 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (Topology.WithUpper ℝ)))
theorem fact944 : ¬(TopologyByExample.CountablyMetacompactSpace (Topology.WithUpper ℝ)) :=
  have h1722 : Nontrivial ℝ := inferInstance
  let : Nontrivial ℝ := h1722
  have h1723 : Nonempty ℝ := (by
    let X := ℝ
    let h_nontrivial := h1722
    exact (inferInstance))
  let : Nonempty ℝ := h1723
  have h1724 : NoMinOrder ℝ := inferInstance
  let : NoMinOrder ℝ := h1724
  have h1725 : ∃ f : ℝ → ℝ, StrictMono f := ⟨id, strictMono_id⟩
  have h1726 : ∃ s : Set ℝ, s.Countable ∧ ∀ x, ∃ y ∈ s, y ≤ x := (by
    let X := ℝ
    let h_nontrivial := h1722
    let h_nonempty := h1723
    let h_no_bot := h1724
    let h_embeds_in_reals := h1725
    exact TopologyByExample.RightOrderTopologies.countableCoinitial_of_embeds h_embeds_in_reals)
  (by
    let X := ℝ
    let h_nontrivial := h1722
    let h_nonempty := h1723
    let h_no_bot := h1724
    let h_embeds_in_reals := h1725
    let h_countable_coinitial := h1726
    exact (TopologyByExample.RightOrderTopologies.not_countablyMetacompact_of_countableCoinitial
      h_countable_coinitial))
theorem fact945 : ¬(TopologyByExample.CountablyParacompactSpace (Topology.WithUpper ℝ)) :=
  propLogic1 _ _ fact944 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (Topology.WithUpper ℝ)))
theorem fact946 : ¬(DiscreteTopology (Topology.WithUpper ℝ)) :=
  propLogic1 _ _ fact939 (fun _ ↦ «conditional_rule.discrete-implies-compact-open-homeo-group» (X
    := (Topology.WithUpper ℝ)))
theorem fact947 : PreirreducibleSpace (Topology.WithUpper ℝ) :=
  propLogic4 _ _ fact940 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (Topology.WithUpper ℝ)))
theorem fact948 : TopologyByExample.UltraconnectedSpace (Topology.WithUpper ℝ) :=
  propLogic4 _ _ fact940 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-ultraconnected»
    (X := (Topology.WithUpper ℝ)))
theorem fact949 : ∀ s : Set (Topology.WithUpper ℝ), s.Infinite → ∃ x, AccPt x (𝓟 s) :=
  propLogic3 _ _ fact948 (fun _ ↦ «conditional_rule.ultraconnected-implies-limit-point-compact» (X
    := (Topology.WithUpper ℝ)))
theorem fact950 : TopologyByExample.LocallyArcConnectedSpace (Topology.WithUpper ℝ) :=
    TopologyByExample.RightRayArcs.local_arc
theorem fact951 : LocallyPathConnectedSpace (Topology.WithUpper ℝ) :=
  propLogic4 _ _ fact950 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (Topology.WithUpper ℝ)))
theorem fact952 : LocallyConnectedSpace (Topology.WithUpper ℝ) :=
  propLogic3 _ _ fact951 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (Topology.WithUpper
    ℝ)))
theorem fact953 : NormalSpace (Topology.WithUpper ℝ) :=
  propLogic4 _ _ fact941 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (Topology.WithUpper ℝ)))
theorem fact954 : ¬(ParacompactSpace (Topology.WithUpper ℝ)) :=
  propLogic1 _ _ fact945 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (Topology.WithUpper ℝ)))
theorem fact955 : TopologyByExample.StronglyConnectedSpace (Topology.WithUpper ℝ) :=
  propLogic4 _ _ fact947 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (Topology.WithUpper ℝ)))
theorem fact956 : ¬(Subsingleton (Topology.WithUpper ℝ)) :=
  have h1748 : Nontrivial ℝ := inferInstance
  let : Nontrivial ℝ := h1748
  (by
    let X := ℝ
    let h_nontrivial := h1748
    exact (TopologyByExample.RightOrderTopologies.not_subsingleton))
theorem fact957 : T0Space (Topology.WithUpper ℝ) :=
  (by
    let X := ℝ
    exact (inferInstance))
theorem fact958 : ¬(T1Space (Topology.WithUpper ℝ)) :=
  propLogic10 _ _ _ fact949 fact937 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X := (Topology.WithUpper
    ℝ)) (h2 := h2))
theorem fact959 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (Topology.WithUpper ℝ)) :=
  propLogic10 _ _ _ fact951 fact946 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (Topology.WithUpper ℝ)))
theorem fact960 : ¬(CountablyCompactSpace (Topology.WithUpper ℕᵒᵈ)) :=
  have h1756 : Nontrivial ℕᵒᵈ := inferInstanceAs (Nontrivial ℕ)
  let : Nontrivial ℕᵒᵈ := h1756
  have h1757 : Nonempty ℕᵒᵈ := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h1756
    exact (inferInstance))
  let : Nonempty ℕᵒᵈ := h1757
  have h1758 : NoMinOrder ℕᵒᵈ := inferInstance
  let : NoMinOrder ℕᵒᵈ := h1758
  have h1759 : Countable ℕᵒᵈ := inferInstanceAs (Countable ℕ)
  let : Countable ℕᵒᵈ := h1759
  have h1760 : ∃ s : Set ℕᵒᵈ, s.Countable ∧ ∀ x, ∃ y ∈ s, y ≤ x := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h1756
    let h_nonempty := h1757
    let h_no_bot := h1758
    let h_countable := h1759
    exact TopologyByExample.RightOrderTopologies.countableCoinitial_of_countable)
  (by
    let X := ℕᵒᵈ
    let h_nontrivial := h1756
    let h_nonempty := h1757
    let h_no_bot := h1758
    let h_countable := h1759
    let h_countable_coinitial := h1760
    exact (TopologyByExample.RightOrderTopologies.not_countablyCompactSpace h_countable_coinitial))
theorem fact961 : ¬(CompactSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic0 _ _ fact960 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (Topology.WithUpper ℕᵒᵈ)))
theorem fact962 : TopologyByExample.HereditarilyConnectedSpace (Topology.WithUpper ℕᵒᵈ) :=
  (by
    let X := ℕᵒᵈ
    exact (TopologyByExample.RightOrderTopologies.hereditarilyConnectedSpace))
theorem fact963 : CompletelyNormalSpace (Topology.WithUpper ℕᵒᵈ) :=
  propLogic3 _ _ fact962 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X := (Topology.WithUpper
    ℕᵒᵈ)))
theorem fact964 : PreirreducibleSpace (Topology.WithUpper ℕᵒᵈ) :=
  propLogic4 _ _ fact962 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (Topology.WithUpper ℕᵒᵈ)))
theorem fact965 : T0Space (Topology.WithUpper ℕᵒᵈ) :=
  (by
    let X := ℕᵒᵈ
    exact (inferInstance))
theorem fact966 : ¬(Subsingleton (Topology.WithUpper ℕᵒᵈ)) :=
  have h1772 : Nontrivial ℕᵒᵈ := inferInstanceAs (Nontrivial ℕ)
  let : Nontrivial ℕᵒᵈ := h1772
  (by
    let X := ℕᵒᵈ
    let h_nontrivial := h1772
    exact (TopologyByExample.RightOrderTopologies.not_subsingleton))
theorem fact967 : ¬(IndiscreteTopology (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic38 _ _ _ fact965 fact966 (fun _ _ ↦
    «conditional_rule.indiscrete-t0-implies-subsingleton» (X := (Topology.WithUpper ℕᵒᵈ)))
theorem fact968 : ¬(RegularSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic9 _ _ _ fact964 fact967 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X := (Topology.WithUpper ℕᵒᵈ)))
theorem fact969 : ¬(CompletelyRegularSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic0 _ _ fact968 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (Topology.WithUpper ℕᵒᵈ)))
theorem fact970 : TopologyByExample.UltraconnectedSpace (Topology.WithUpper ℕᵒᵈ) :=
  propLogic4 _ _ fact962 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-ultraconnected»
    (X := (Topology.WithUpper ℕᵒᵈ)))
theorem fact971 : TopologyByExample.PathPreconnectedSpace (Topology.WithUpper ℕᵒᵈ) :=
  propLogic3 _ _ fact970 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ)))
theorem fact972 : PreconnectedSpace (Topology.WithUpper ℕᵒᵈ) :=
  propLogic3 _ _ fact971 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ)))
theorem fact973 : ¬(TopologyByExample.CountablyMetacompactSpace (Topology.WithUpper ℕᵒᵈ)) :=
  have h1783 : Nontrivial ℕᵒᵈ := inferInstanceAs (Nontrivial ℕ)
  let : Nontrivial ℕᵒᵈ := h1783
  have h1784 : Nonempty ℕᵒᵈ := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h1783
    exact (inferInstance))
  let : Nonempty ℕᵒᵈ := h1784
  have h1785 : NoMinOrder ℕᵒᵈ := inferInstance
  let : NoMinOrder ℕᵒᵈ := h1785
  have h1786 : Countable ℕᵒᵈ := inferInstanceAs (Countable ℕ)
  let : Countable ℕᵒᵈ := h1786
  have h1787 : ∃ s : Set ℕᵒᵈ, s.Countable ∧ ∀ x, ∃ y ∈ s, y ≤ x := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h1783
    let h_nonempty := h1784
    let h_no_bot := h1785
    let h_countable := h1786
    exact TopologyByExample.RightOrderTopologies.countableCoinitial_of_countable)
  (by
    let X := ℕᵒᵈ
    let h_nontrivial := h1783
    let h_nonempty := h1784
    let h_no_bot := h1785
    let h_countable := h1786
    let h_countable_coinitial := h1787
    exact (TopologyByExample.RightOrderTopologies.not_countablyMetacompact_of_countableCoinitial
      h_countable_coinitial))
theorem fact974 : ¬(TopologyByExample.CountablyParacompactSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic1 _ _ fact973 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (Topology.WithUpper ℕᵒᵈ)))
theorem fact975 : TopologyByExample.RigidSpace (Topology.WithUpper ℕᵒᵈ) :=
    TopologyByExample.HomeoGroups.rightOrderRevNat_rigid
theorem fact976 : TopologyByExample.HomeomorphismFixedPointProperty (Topology.WithUpper ℕᵒᵈ) :=
  propLogic89 _ _ _ fact975 fact966 (fun _ h2 ↦
    «conditional_rule.rigid-not-hfpp-implies-subsingleton» (X := (Topology.WithUpper ℕᵒᵈ)) (h2 :=
    h2))
theorem fact977 : ¬(DiscreteTopology (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic8 _ _ _ fact976 fact966 (fun _ _ ↦ «conditional_rule.discrete-hfpp-implies-subsingleton»
    (X := (Topology.WithUpper ℕᵒᵈ)))
theorem fact978 : LocallyPathConnectedSpace (Topology.WithUpper ℕᵒᵈ) :=
  propLogic4 _ _ fact962 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-locally-path-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ)))
theorem fact979 : LocallyConnectedSpace (Topology.WithUpper ℕᵒᵈ) :=
  propLogic3 _ _ fact978 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (Topology.WithUpper
    ℕᵒᵈ)))
theorem fact980 : NormalSpace (Topology.WithUpper ℕᵒᵈ) :=
  propLogic4 _ _ fact963 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (Topology.WithUpper ℕᵒᵈ)))
theorem fact981 : ¬(ParacompactSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic1 _ _ fact974 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (Topology.WithUpper ℕᵒᵈ)))
theorem fact982 : ¬(PerfectlyNormalSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic1 _ _ fact974 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (Topology.WithUpper ℕᵒᵈ)))
theorem fact983 : TopologyByExample.ScatteredSpace (Topology.WithUpper ℕᵒᵈ) :=
  have h1805 : WellFoundedGT ℕᵒᵈ := inferInstance
  let : WellFoundedGT ℕᵒᵈ := h1805
  (by
    let X := ℕᵒᵈ
    let h_reverse_well_ordered := h1805
    exact (TopologyByExample.RightOrderTopologies.scatteredSpace))
theorem fact984 : TopologyByExample.StronglyConnectedSpace (Topology.WithUpper ℕᵒᵈ) :=
  propLogic4 _ _ fact964 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (Topology.WithUpper ℕᵒᵈ)))
theorem fact985 : ¬(ZeroDimensionalSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic9 _ _ _ fact979 fact982 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (Topology.WithUpper ℕᵒᵈ)))
theorem fact986 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.RudinArcSpace) :=
  propLogic0 _ _ fact382 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact987 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.RudinArcSpace) :=
  propLogic0 _ _ fact986 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact988 : ¬(∃ o : LinearOrder TopologyByExample.RudinArcSpace, @OrderTopology
    TopologyByExample.RudinArcSpace _ o.toPreorder) := by
  have h1816 : (∃ o : LinearOrder TopologyByExample.RudinArcSpace, @OrderTopology
    TopologyByExample.RudinArcSpace _ o.toPreorder) → (CompletelyNormalSpace
    TopologyByExample.RudinArcSpace) := by
    let X : Type _ := TopologyByExample.RudinArcSpace
    intro h1
    exact («conditional_rule.linearly-orderable-implies-completely-normal» (X := X) (h1 := h1) :
    CompletelyNormalSpace TopologyByExample.RudinArcSpace)
  have h1815 : ¬(∃ o : LinearOrder TopologyByExample.RudinArcSpace, @OrderTopology
    TopologyByExample.RudinArcSpace _ o.toPreorder) := propLogic1 (CompletelyNormalSpace
    TopologyByExample.RudinArcSpace) (∃ o : LinearOrder TopologyByExample.RudinArcSpace,
    @OrderTopology TopologyByExample.RudinArcSpace _ o.toPreorder) fact381 h1816
  exact h1815
theorem fact989 : ¬(DiscreteTopology TopologyByExample.RudinArcSpace) :=
  propLogic0 _ _ fact988 (fun _ ↦ «conditional_rule.discrete-implies-linearly-orderable» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact990 : T0Space TopologyByExample.RudinArcSpace :=
  propLogic3 _ _ fact367 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact991 : TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.RudinArcSpace :=
  propLogic6 _ _ _ fact389 fact990 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact992 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.RudinArcSpace) :=
  propLogic103 _ _ _ _ _ fact990 fact387 fact402 fact381 (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-completely-normal» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact993 : ¬(IndiscreteTopology TopologyByExample.RudinArcSpace) :=
  propLogic0 _ _ fact382 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact994 : TopologyByExample.LocallyArcConnectedSpace TopologyByExample.RudinArcSpace :=
  propLogic49 _ _ _ fact366 fact371 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact995 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.RudinArcSpace) :=
  propLogic27 _ _ _ fact994 fact989 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact996 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.RudinArcSpace) :=
  propLogic10 _ _ _ fact388 fact993 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact997 : ¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.RudinArcSpace) :=
  propLogic11 _ _ _ fact387 fact996 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact998 : ¬(TotallyDisconnectedSpace TopologyByExample.RudinArcSpace) :=
  propLogic9 _ _ _ fact370 fact989 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact999 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RudinArcSpace) :=
  propLogic10 _ _ _ fact371 fact989 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact1000 : ¬(TotallySeparatedSpace TopologyByExample.RudinArcSpace) :=
  propLogic1 _ _ fact998 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.RudinArcSpace)))
theorem fact1001 : T25Space TopologyByExample.RudinArcSpace :=
  propLogic4 _ _ fact991 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact1002 : ¬(ZeroDimensionalSpace TopologyByExample.RudinArcSpace) :=
  propLogic9 _ _ _ fact402 fact382 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.RudinArcSpace)))
theorem fact1003 : T0Space Prop := inferInstance
theorem fact1004 : ¬(T1Space Prop) := TopologyByExample.Sierpinski.not_t1Space
theorem fact1005 : ¬(T2Space Prop) :=
  propLogic1 _ _ fact1004 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (Prop)))
theorem fact1006 : ¬(TopologyByExample.AdmitsTopologicalGroupStructure Prop) :=
  propLogic12 _ _ _ fact1003 fact1005 (fun _ _ ↦ «conditional_rule.t0-admits-group-implies-t2» (X
    := (Prop)))
theorem fact1007 : Finite Prop := inferInstance
theorem fact1008 : TopologyByExample.ScatteredSpace Prop :=
  propLogic6 _ _ _ fact1007 fact1003 (fun _ _ ↦ «conditional_rule.finite-t0-implies-scattered» (X
    := (Prop)))
theorem condition1009 : Nonempty Prop := by
  have h1852 : Nonempty Prop := inferInstance
  exact h1852
theorem fact1010 : ¬(Subsingleton Prop) :=
  have _h1853 : Nonempty Prop := condition1009
  propLogic1 _ _ fact1006 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-admits-topological-group-structure» (X :=
    (Prop)))
theorem fact1011 : ¬(TopologyByExample.ArcConnectedSpace Prop) :=
  propLogic8 _ _ _ fact1008 fact1010 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (Prop)))
theorem fact1012 : CompactSpace Prop :=
  propLogic3 _ _ fact1007 (fun _ ↦ «conditional_rule.finite-implies-compact» (X := (Prop)))
theorem fact1013 : ¬(TopologicalSpace.MetrizableSpace Prop) :=
  propLogic0 _ _ fact1005 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (Prop)))
theorem fact1014 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace Prop) :=
  propLogic0 _ _ fact1013 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (Prop)))
theorem fact1015 : CompletelyNormalSpace Prop := inferInstance
theorem fact1016 : ¬(R0Space Prop) :=
  propLogic8 _ _ _ fact1003 fact1004 (fun _ _ ↦ «conditional_rule.r0-t0-implies-t1» (X := (Prop)))
theorem fact1017 : ¬(RegularSpace Prop) :=
  propLogic1 _ _ fact1016 (fun _ ↦ «conditional_rule.regular-implies-r0» (X := (Prop)))
theorem fact1018 : ¬(CompletelyRegularSpace Prop) :=
  propLogic0 _ _ fact1017 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (Prop)))
theorem fact1019 : TopologyByExample.PathPreconnectedSpace Prop :=
    TopologyByExample.Sierpinski.pathPreconnectedSpace
theorem fact1020 : PreconnectedSpace Prop :=
  propLogic3 _ _ fact1019 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (Prop)))
theorem fact1021 : NormalSpace Prop :=
  propLogic4 _ _ fact1015 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (Prop)))
theorem fact1022 : TopologyByExample.HasDispersionPoint Prop :=
    TopologyByExample.DispersionExamples.sierpinski_dispersion
theorem fact1023 : LocallyPathConnectedSpace Prop :=
    TopologyByExample.Sierpinski.locallyPathConnectedSpace
theorem fact1024 : LocallyConnectedSpace Prop :=
  propLogic3 _ _ fact1023 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (Prop)))
theorem fact1025 : TopologyByExample.CountablyMetacompactSpace Prop :=
  propLogic104 _ _ _ _ _ fact1003 fact1021 fact1022 fact1024 (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-countably-metacompact»
    (X := (Prop)))
theorem fact1026 : ¬(DiscreteTopology Prop) :=
  propLogic0 _ _ fact1013 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (Prop)))
theorem fact1027 : ¬(T25Space Prop) :=
  propLogic1 _ _ fact1005 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (Prop)))
theorem fact1028 : ¬(TopologyByExample.FunctionallyHausdorffSpace Prop) :=
  propLogic0 _ _ fact1027 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (Prop)))
theorem fact1029 : TopologyByExample.HasClosedPoint Prop :=
  have _h1883 : Nonempty Prop := condition1009
  propLogic6 _ _ _ fact1012 fact1003 (fun _ _ ↦
    «conditional_rule.compact-t0-nonempty-implies-has-closed-point» (X := (Prop)))
theorem fact1030 : PreirreducibleSpace Prop := TopologyByExample.Sierpinski.preirreducibleSpace
theorem fact1031 : ¬(TopologyByExample.LocallyArcConnectedSpace Prop) :=
  propLogic39 _ _ _ fact1008 fact1026 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X := (Prop)))
theorem fact1032 : ParacompactSpace Prop :=
  propLogic4 _ _ fact1012 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (Prop)))
theorem fact1033 : ¬(PerfectlyNormalSpace Prop) :=
  propLogic0 _ _ fact1016 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X := (Prop)))
theorem fact1034 : TopologyByExample.StronglyConnectedSpace Prop :=
  propLogic4 _ _ fact1030 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (Prop)))
theorem fact1035 : ¬(TotallyDisconnectedSpace Prop) :=
  propLogic1 _ _ fact1004 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (Prop)))
theorem fact1036 : ¬(TopologyByExample.TotallyPathDisconnectedSpace Prop) :=
  propLogic1 _ _ fact1004 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (Prop)))
theorem fact1037 : ¬(TotallySeparatedSpace Prop) :=
  propLogic1 _ _ fact1005 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (Prop)))
theorem fact1038 : TopologyByExample.UltraconnectedSpace Prop :=
  propLogic41 _ _ _ fact1021 fact1034 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (Prop)))
theorem fact1039 : ¬(ZeroDimensionalSpace Prop) :=
  propLogic48 _ _ _ fact1003 fact1037 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X := (Prop)))
theorem condition1040 : Nonempty TopologyByExample.IntegerBroom := by
  have h1904 : Nonempty TopologyByExample.IntegerBroom := inferInstance
  exact h1904
theorem fact1041 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))) :=
  have _h1905 : Nonempty TopologyByExample.IntegerBroom := condition1040
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1042 : CompactSpace TopologyByExample.IntegerBroom :=
    TopologyByExample.IntegerBroom.compactSpace
theorem fact1043 : CompactSpace (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
  have _h1908 : Nonempty TopologyByExample.IntegerBroom := condition1040
  propLogic4 _ _ fact1042 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1044 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1045 : PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)) :=
  propLogic3 _ _ fact1044 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))
theorem fact1046 : CountablyCompactSpace TopologyByExample.IntegerBroom :=
  propLogic4 _ _ fact1042 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1047 : TopologyByExample.CountablyParacompactSpace TopologyByExample.IntegerBroom :=
  propLogic4 _ _ fact1046 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1048 : TopologyByExample.CountablyMetacompactSpace TopologyByExample.IntegerBroom :=
  propLogic3 _ _ fact1047 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1049 : TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)) :=
  propLogic105 _ _ fact1048 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1050 : ¬(LocallyConnectedSpace TopologyByExample.IntegerBroom) :=
    TopologyByExample.IntegerBroom.not_locallyConnectedSpace
theorem fact1051 : ¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))) :=
  propLogic32 _ _ fact1050 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1052 : ParacompactSpace TopologyByExample.IntegerBroom :=
  propLogic4 _ _ fact1042 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1053 : ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)) :=
  propLogic14 _ _ fact1052 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1054 : ¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))) :=
  have _h1929 : Nonempty TopologyByExample.IntegerBroom := condition1040
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1055 : ¬(Subsingleton (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))) :=
  propLogic1 _ _ fact1041 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))
theorem fact1056 : T0Space TopologyByExample.IntegerBroom := TopologyByExample.IntegerBroom.t0Space
theorem fact1057 : T0Space (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
  propLogic105 _ _ fact1056 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1058 : Countable TopologyByExample.IntegerBroom :=
    TopologyByExample.IntegerBroom.countable
theorem fact1059 : TopologyByExample.UltraconnectedSpace TopologyByExample.IntegerBroom :=
    TopologyByExample.IntegerBroom.ultraconnectedSpace
theorem fact1060 : NormalSpace TopologyByExample.IntegerBroom :=
  propLogic3 _ _ fact1059 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1061 : ¬(CompletelyNormalSpace TopologyByExample.IntegerBroom) :=
    TopologyByExample.IntegerBroom.not_completelyNormalSpace
theorem fact1062 : ¬(PerfectlyNormalSpace TopologyByExample.IntegerBroom) :=
  propLogic1 _ _ fact1061 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.IntegerBroom)))
theorem fact1063 : ¬(T1Space TopologyByExample.IntegerBroom) :=
  propLogic106 _ _ _ _ fact1058 fact1060 fact1062 (fun _ _ _ ↦
    «conditional_rule.countable-t1-normal-implies-perfectly-normal» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1064 : ¬(T1Space (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))) :=
  propLogic107 _ _ fact1063 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.IntegerBroom)))
theorem fact1065 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))) :=
  propLogic1 _ _ fact1064 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))
theorem fact1066 : ¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic32 _ _ fact607 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1067 : ¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic32 _ _ fact608 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1068 : ¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic107 _ _ fact610 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1069 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1070 : PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic3 _ _ fact1069 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))
theorem fact1071 : TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic105 _ _ fact616 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1072 : TopologyByExample.HasClosedPoint (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1073 : LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic4 _ _ fact617 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1074 : ¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic32 _ _ fact618 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1075 : NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic80 _ _ _ fact619 fact615 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1076 : ¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic13 _ _ fact620 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1077 : ¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic13 _ _ fact621 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1078 : ¬(RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic32 _ _ fact609 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))
theorem fact1079 : ¬(TopologyByExample.AbelianHomeomorphismGroup unitInterval) :=
    TopologyByExample.HomeoGroups.unitInterval_not_abelian
theorem fact1080 : TopologyByExample.ArcConnectedSpace unitInterval :=
    TopologyByExample.arcConnectedSpace_unitInterval
theorem fact1081 : TopologyByExample.LocallyArcConnectedSpace unitInterval :=
    TopologyByExample.locallyArcConnectedSpace_unitInterval
theorem fact1082 : ¬(TopologyByExample.CountableDenseHomogeneousSpace unitInterval) :=
    TopologyByExample.PolishSpaces.unitInterval_not_countableDenseHomogeneous
theorem fact1083 : ¬(DiscreteTopology unitInterval) :=
  propLogic1 _ _ fact1082 (fun _ ↦ «conditional_rule.discrete-implies-countable-dense-homogeneous»
    (X := (unitInterval)))
theorem fact1084 : ¬(TopologyByExample.BiconnectedSpace unitInterval) :=
  propLogic38 _ _ _ fact1081 fact1083 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X := (unitInterval)))
theorem fact1085 : CompactSpace unitInterval := TopologyByExample.UnitInterval.compactSpace
theorem fact1086 : TopologicalSpace.MetrizableSpace unitInterval :=
    TopologyByExample.UnitInterval.metrizableSpace
theorem fact1087 : WeaklyLocallyCompactSpace unitInterval :=
  propLogic4 _ _ fact1085 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (unitInterval)))
theorem fact1088 : TopologicalSpace.IsCompletelyMetrizableSpace unitInterval :=
  propLogic5 _ _ _ fact1086 fact1087 (fun _ _ ↦
    «conditional_rule.metrizable-weakly-locally-compact-implies-completely-metrizable» (X :=
    (unitInterval)))
theorem fact1089 : ∃ o : LinearOrder unitInterval, @OrderTopology unitInterval _ o.toPreorder :=
    TopologyByExample.CompactHausdorff.unitInterval_linearlyOrderable
theorem fact1090 : CompletelyNormalSpace unitInterval := by
  infer_instance
theorem fact1091 : RegularSpace unitInterval :=
  propLogic4 _ _ fact1086 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (unitInterval)))
theorem fact1092 : CompletelyRegularSpace unitInterval :=
  propLogic5 _ _ _ fact1091 fact1087 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (unitInterval)))
theorem fact1093 : TopologyByExample.FixedPointProperty unitInterval :=
    TopologyByExample.PolishSpaces.unitInterval_fixedPointProperty
theorem fact1094 : PreconnectedSpace unitInterval :=
  propLogic3 _ _ fact1093 (fun _ ↦ «conditional_rule.fixed-point-property-implies-connected» (X :=
    (unitInterval)))
theorem fact1095 : CountablyCompactSpace unitInterval :=
  propLogic4 _ _ fact1085 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (unitInterval)))
theorem fact1096 : PerfectlyNormalSpace unitInterval :=
  propLogic4 _ _ fact1086 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (unitInterval)))
theorem fact1097 : TopologyByExample.CountablyParacompactSpace unitInterval :=
  propLogic3 _ _ fact1096 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X := (unitInterval)))
theorem fact1098 : TopologyByExample.CountablyMetacompactSpace unitInterval :=
  propLogic3 _ _ fact1097 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (unitInterval)))
theorem fact1099 : TopologyByExample.CWComplexSpace unitInterval :=
    TopologyByExample.CWManifolds.unitInterval_cwComplexSpace
theorem fact1100 : TopologyByExample.EmbeddableInRealLine unitInterval :=
    TopologyByExample.PolishSpaces.unitInterval_embeddableInRealLine
theorem fact1101 : FirstCountableTopology unitInterval :=
  propLogic3 _ _ fact1086 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (unitInterval)))
theorem fact1102 : TopologyByExample.SubmetrizableSpace unitInterval :=
  propLogic4 _ _ fact1086 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (unitInterval)))
theorem fact1103 : TopologyByExample.FunctionallyHausdorffSpace unitInterval :=
  propLogic3 _ _ fact1102 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (unitInterval)))
theorem fact1104 : T2Space unitInterval :=
  propLogic4 _ _ fact1086 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (unitInterval)))
theorem fact1105 : T1Space unitInterval :=
  propLogic3 _ _ fact1104 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (unitInterval)))
theorem condition1106 : Nonempty unitInterval := by
  have h2006 : Nonempty unitInterval := inferInstance
  exact h2006
theorem fact1107 : TopologyByExample.HasClosedPoint unitInterval :=
  have _h2007 : Nonempty unitInterval := condition1106
  propLogic3 _ _ fact1105 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (unitInterval)))
theorem fact1108 : ¬(TopologyByExample.HasDispersionPoint unitInterval) :=
  propLogic1 _ _ fact1084 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (unitInterval)))
theorem fact1109 : LocallyConnectedSpace unitInterval :=
  propLogic4 _ _ fact1099 (fun _ ↦ «conditional_rule.cw-complex-implies-locally-connected» (X :=
    (unitInterval)))
theorem fact1110 : LocallyPathConnectedSpace unitInterval :=
  propLogic4 _ _ fact1081 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (unitInterval)))
theorem fact1111 : NormalSpace unitInterval :=
  propLogic4 _ _ fact1090 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (unitInterval)))
theorem fact1112 : ParacompactSpace unitInterval :=
  propLogic4 _ _ fact1086 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (unitInterval)))
theorem fact1113 : TopologyByExample.PathPreconnectedSpace unitInterval :=
  propLogic4 _ _ fact1080 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (unitInterval)))
theorem fact1114 : ¬(TopologyByExample.PunctiformSpace unitInterval) :=
    TopologyByExample.PolishSpaces.unitInterval_not_punctiform
theorem fact1115 : ¬(TopologyByExample.ScatteredSpace unitInterval) :=
  propLogic27 _ _ _ fact1081 fact1083 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X := (unitInterval)))
theorem fact1116 : SecondCountableTopology unitInterval :=
  propLogic4 _ _ fact1100 (fun _ ↦
    «conditional_rule.embeddable-in-real-line-implies-second-countable» (X := (unitInterval)))
theorem fact1117 : ¬(Subsingleton unitInterval) :=
  propLogic1 _ _ fact1079 (fun _ ↦
    «conditional_rule.subsingleton-implies-abelian-homeomorphism-group» (X := (unitInterval)))
theorem fact1118 : ¬(TopologyByExample.StronglyConnectedSpace unitInterval) :=
  propLogic66 _ _ _ fact1103 fact1117 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (unitInterval)))
theorem fact1119 : T0Space unitInterval :=
  propLogic3 _ _ fact1105 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (unitInterval)))
theorem fact1120 : ¬(TotallyDisconnectedSpace unitInterval) :=
  propLogic1 _ _ fact1114 (fun _ ↦ «conditional_rule.totally-disconnected-implies-punctiform» (X :=
    (unitInterval)))
theorem fact1121 : ¬(TopologyByExample.TotallyPathDisconnectedSpace unitInterval) :=
  propLogic10 _ _ _ fact1110 fact1083 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (unitInterval)))
theorem fact1122 : ¬(TotallySeparatedSpace unitInterval) :=
  propLogic1 _ _ fact1120 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (unitInterval)))
theorem fact1123 : T25Space unitInterval :=
  propLogic4 _ _ fact1103 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (unitInterval)))
theorem fact1124 : ¬(ZeroDimensionalSpace unitInterval) :=
  propLogic48 _ _ _ fact1119 fact1122 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X := (unitInterval)))
theorem fact1125 : T2Space TopologyByExample.HewittCondensedRudinArc :=
    TopologyByExample.HewittCondensedRudinArc.t2Space
theorem fact1126 : T1Space TopologyByExample.HewittCondensedRudinArc :=
  propLogic3 _ _ fact1125 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))
theorem condition1127 : Nonempty TopologyByExample.HewittCondensedRudinArc := by
  have h2045 : Nonempty TopologyByExample.HewittCondensedRudinArc := inferInstance
  exact h2045
theorem fact1128 : TopologyByExample.HasClosedPoint TopologyByExample.HewittCondensedRudinArc :=
  have _h2046 : Nonempty TopologyByExample.HewittCondensedRudinArc := condition1127
  propLogic3 _ _ fact1126 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))
theorem fact1129 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittCondensedRudinArc :=
    TopologyByExample.HewittCondensedRudinArc.stronglyConnectedSpace
theorem fact1130 : PreconnectedSpace TopologyByExample.HewittCondensedRudinArc :=
  propLogic3 _ _ fact1129 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))
theorem fact1131 : LocallyPathConnectedSpace TopologyByExample.HewittCondensedRudinArc :=
    TopologyByExample.HewittCondensedRudinArc.locallyPathConnectedSpace
theorem fact1132 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittCondensedRudinArc :=
  propLogic49 _ _ _ fact1125 fact1131 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))
theorem fact1133 : TopologyByExample.ArcConnectedSpace TopologyByExample.HewittCondensedRudinArc :=
  propLogic108 _ _ _ _ fact1130 fact1132 fact1125 (fun _ _ _ ↦
    «conditional_rule.connected-locally-arc-connected-hausdorff-implies-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))
theorem fact1134 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
  propLogic109 _ _ _ _ _ fact1128 fact265 fact1133 fact241 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact1135 : LocallyConnectedSpace TopologyByExample.HewittCondensedRudinArc :=
  propLogic3 _ _ fact1131 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))
theorem fact1136 : ¬(Subsingleton TopologyByExample.HewittCondensedRudinArc) :=
    TopologyByExample.HewittCondensedRudinArc.not_subsingleton
theorem fact1137 : ¬(PreirreducibleSpace TopologyByExample.HewittCondensedRudinArc) :=
  propLogic38 _ _ _ fact1125 fact1136 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))
theorem fact1138 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.HewittCondensedRudinArc)
    :=
  propLogic53 _ _ _ _ fact1126 fact1135 fact1137 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))
theorem fact1139 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittCondensedRudinArc) :=
  propLogic1 _ _ fact1138 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))
theorem condition1140 : Nontrivial TopologyByExample.HewittCondensedComb := by
  have h2064 : Nontrivial TopologyByExample.HewittCondensedComb := inferInstance
  exact h2064
theorem fact1141 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  have _h2065 : Nontrivial TopologyByExample.HewittCondensedComb := condition1140
  propLogic110 _ _ _ _ _ _ fact1128 fact265 fact1130 fact261 fact1139
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittCondensedComb)))
theorem fact1142 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
  propLogic109 _ _ _ _ _ fact1128 fact265 fact1130 fact261 («conditional_rule.wedge-connected» (X
    := (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittCondensedComb)))
theorem fact1143 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittCondensedRudinArc) :=
    TopologyByExample.HewittCondensedRudinArc.not_countablyMetacompactSpace
theorem fact1144 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))) :=
  propLogic111 _ _ _ _ _ fact1128 fact265 fact1143 («conditional_rule.wedge-countably-metacompact»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact1145 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittCondensedComb)))
theorem fact1146 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic1 _ _ fact1141 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))
theorem fact1147 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic112 _ _ _ _ _ fact1128 fact265 fact255 («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittCondensedComb)))
theorem fact1148 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) :=
  propLogic112 _ _ _ _ _ fact1128 fact265 fact256 («conditional_rule.wedge-locally-path-connected»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact1149 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittCondensedRudinArc :=
  propLogic41 _ _ _ fact1130 fact1131 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)))
theorem fact1150 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
  propLogic113 _ _ _ _ _ fact1128 fact265 fact1149 fact240 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittCondensedComb)))
theorem fact1151 : RegularSpace TopologyByExample.HewittCondensedRudinArc :=
    TopologyByExample.HewittCondensedRudinArc.regularSpace
theorem fact1152 : RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
  propLogic113 _ _ _ _ _ fact1128 fact265 fact1151 fact242 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittCondensedComb)))
theorem fact1153 : TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) :=
  propLogic113 _ _ _ _ _ fact1128 fact265 fact1129 fact245
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittCondensedComb)))
theorem fact1154 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay)) :=
  propLogic25 _ («conditional_rule.indiscrete-tail-blowup-has-closed-point» (X := (OnePoint
    TopologyByExample.OpenLongRay)))
theorem fact1155 : TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)) :=
  propLogic25 _ («conditional_rule.indiscrete-tail-blowup-has-closed-point» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact1156 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic24 _ _ fact313 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact1157 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) :=
  propLogic114 _ _ _ _ _ fact1154 fact1155 fact1156 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1158 : CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic61 _ _ _ fact313 fact326 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (OnePoint TopologyByExample.OpenLongRay)))
theorem fact1159 : TopologyByExample.HasClosedPoint TopologyByExample.WarsawCircle :=
  have _h2100 : Nonempty TopologyByExample.WarsawCircle := condition705
  propLogic3 _ _ fact726 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact1160 : CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)) :=
  propLogic43 _ _ _ fact1159 fact712 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (TopologyByExample.WarsawCircle)))
theorem fact1161 : CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) :=
  propLogic70 _ _ _ _ _ fact1154 fact1155 fact1158 fact1160
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))
theorem fact1162 : CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic61 _ _ _ fact313 fact328 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (OnePoint TopologyByExample.OpenLongRay)))
theorem fact1163 : RegularSpace TopologyByExample.WarsawCircle :=
  propLogic4 _ _ fact710 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact1164 : CompactSpace TopologyByExample.WarsawCircle :=
    TopologyByExample.WarsawCircle.instCompactSpace
theorem fact1165 : WeaklyLocallyCompactSpace TopologyByExample.WarsawCircle :=
  propLogic4 _ _ fact1164 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact1166 : CompletelyRegularSpace TopologyByExample.WarsawCircle :=
  propLogic5 _ _ _ fact1163 fact1165 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact1167 : CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)) :=
  propLogic43 _ _ _ fact1159 fact1166 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (TopologyByExample.WarsawCircle)))
theorem fact1168 : CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) :=
  propLogic70 _ _ _ _ _ fact1154 fact1155 fact1162 fact1167
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))
theorem fact1169 : PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic61 _ _ _ fact313 fact334 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact1170 : PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)) :=
  propLogic43 _ _ _ fact1159 fact717 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact1171 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) :=
  propLogic70 _ _ _ _ _ fact1154 fact1155 fact1169 fact1170 («conditional_rule.wedge-connected» (X
    := (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1172 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay)) :=
  propLogic81 _ _ _ fact313 fact357 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact1173 : ¬(T2Space (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic10 _ _ _ fact1172 fact1156 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact1174 : ¬(T25Space (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic1 _ _ fact1173 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact1175 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic0 _ _ fact1174 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact1176 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) :=
  propLogic114 _ _ _ _ _ fact1154 fact1155 fact1175
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))
theorem fact1177 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1178 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic47 _ _ fact313 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (OnePoint TopologyByExample.OpenLongRay)))
theorem fact1179 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) :=
  propLogic73 _ _ _ _ _ fact1154 fact1155 fact1178 («conditional_rule.wedge-locally-arc-connected»
    (X := (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1180 : ¬(LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) :=
  propLogic46 _ _ _ fact1159 fact718 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (TopologyByExample.WarsawCircle)))
theorem fact1181 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) :=
  propLogic74 _ _ _ _ _ fact1154 fact1155 fact1180 («conditional_rule.wedge-locally-connected» (X
    := (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1182 : ¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic84 _ _ _ fact313 fact321
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)))
theorem fact1183 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) :=
  propLogic73 _ _ _ _ _ fact1154 fact1155 fact1182 («conditional_rule.wedge-locally-path-connected»
    (X := (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1184 : NormalSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic81 _ _ _ fact313 fact353 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact1185 : NormalSpace TopologyByExample.WarsawCircle :=
  propLogic6 _ _ _ fact1164 fact725 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact1186 : NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)) :=
  propLogic45 _ _ _ fact1159 fact1185 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact1187 : NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) :=
  propLogic72 _ _ _ _ _ fact1154 fact1155 fact1184 fact1186 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1188 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)) :=
  propLogic45 _ _ _ fact1159 fact703 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (TopologyByExample.WarsawCircle)))
theorem fact1189 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) :=
  propLogic72 _ _ _ _ _ fact1154 fact1155 fact1172 fact1188
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))
theorem fact1190 : RegularSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) :=
  propLogic81 _ _ _ fact313 fact359 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)))
theorem fact1191 : RegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)) :=
  propLogic45 _ _ _ fact1159 fact1163 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.WarsawCircle)))
theorem fact1192 : RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) :=
  propLogic72 _ _ _ _ _ fact1154 fact1155 fact1190 fact1191 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1193 : ¬(T0Space (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic47 _ _ fact313 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)))
theorem fact1194 : ¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) :=
  propLogic73 _ _ _ _ _ fact1154 fact1155 fact1193 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1195 : ¬(T1Space (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) :=
  propLogic1 _ _ fact1193 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))
theorem fact1196 : ¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) :=
  propLogic73 _ _ _ _ _ fact1154 fact1155 fact1195 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1197 : ¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) :=
  propLogic73 _ _ _ _ _ fact1154 fact1155 fact1173 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
theorem fact1198 : ¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) :=
  propLogic73 _ _ _ _ _ fact1154 fact1155 fact1174 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shared01
