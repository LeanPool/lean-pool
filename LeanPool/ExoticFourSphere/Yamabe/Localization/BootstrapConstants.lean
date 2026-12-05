/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.ScalarBootstrap
public import LeanPool.ExoticFourSphere.Yamabe.Localization.DetectionBounds
public import LeanPool.ExoticFourSphere.Yamabe.Localization.SignOrbitDef
public import LeanPool.ExoticFourSphere.Yamabe.Localization.EnergySpliceDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.CalibrationProjection

/-!
Integrated energy terms for the localization estimates.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Localization.Energy.Bootstrap

open Manifolds Monopole Clutching
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Yamabe.NormedInstances

section

venues X E

/-- Data for bounded consisting of `spin`, `sd`. -/
structure Bounded (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X) (L : ℝ) :
    Prop where
  spin (x) : ‖z.v x‖ ≤ L
  sd (x) : ‖q.Fplus B z.A x‖ ≤ L

end

/-- A uniform bound on configurations satisfying the estimate hypotheses. -/
def APriori (A C L : ℝ) : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z
      : Configuration X}
    {t : ℝ},
    EstimateHypotheses b o q B z A C t → Bounded q B z L

/-- A bound on the regular-orbit integral under the configuration and cutoff-mass bounds. -/
def ClampBound (L H : ℝ) : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z
      : Configuration X}
    {t : ℝ}
    {A C : ℝ},
    EstimateHypotheses b o q B z A C t → Bounded q B z L →
    (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) ≤ volumeTarget + 1 → regularOrbitIntegral b q z ≤ H

/-- A small regular-orbit integral and a cutoff-mass lower bound imply freeness. -/
def Detect (η : ℝ) : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z
      : Configuration X}
    {t : ℝ}
    {A C : ℝ},
    EstimateHypotheses b o q B z A C t →
    volumeTarget / 2 ≤ (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) →
    regularOrbitIntegral b q z ≤ η → FreePoint z

/-- Constants and estimates for the bootstrap from local bounds to freeness. -/
structure BootstrapConstants (A C : ℝ) where
  /-- L of `BootstrapConstants`, of type `ℝ`. -/
  L : ℝ
  /-- The radius parameter in the splice and regular-orbit bounds. -/
  ρ : ℝ
  /-- P of `BootstrapConstants`, of type `ℝ`. -/
  P : ℝ
  /-- Q of `BootstrapConstants`, of type `ℝ`. -/
  Q : ℝ
  /-- H of `BootstrapConstants`, of type `ℝ`. -/
  H : ℝ
  /-- The smallness threshold in the freeness criterion. -/
  η : ℝ
  hA : 1 ≤ A
  hC : A ≤ C
  hL : 1 ≤ L
  hQ : 1 ≤ Q
  pos : 0 < η
  le : η ≤ 1
  apriori : APriori A C L
  splice : SpliceBounds A C L ρ P
  orbit : OrbitBounds A C L ρ Q
  clamp : ClampBound L H
  detect : Detect η
  works : IntegralTerms.BootstrapEstimate P Q H η

/-- Integral terms augmented by the anti-self-dual and per-node charge contributions. -/
structure ChargeTerms extends IntegralTerms where
  /-- Asd of `ChargeTerms`, of type `ℝ`. -/
  asd : ℝ
  /-- Cw of `ChargeTerms`, of type `Node → ℝ`. -/
  cw : Node → ℝ

namespace ChargeTerms

/-- Add the integral terms and the curvature contributions componentwise. -/
instance : Add ChargeTerms where
  add a b := ⟨a.toIntegralTerms + b.toIntegralTerms, a.asd + b.asd, a.cw + b.cw⟩

/-- Surplus defined by `a.cw i + volumeTarget * target i`. -/
def surplus (a : ChargeTerms) (i : Node) : ℝ :=
  a.cw i + volumeTarget * target i

/-- The balance with `asd`, `total`, `b`, `h`. -/
structure Balance (a : ChargeTerms) : Prop where
  asd : 0 ≤ a.asd
  total : ∑ i, a.cw i = a.sdB + a.sdH - a.asd
  b : a.cw (some 1) ≤ a.sdB
  h : (∑ i, a.cw i) - a.cw (some 1) ≤ a.sdH

variable {A C : ℝ}

/-- The contribution with `spliced`, `balance`. -/
structure Contribution (a : ChargeTerms) (s : BootstrapConstants A C) (t : ℝ) : Prop where
  spliced : a.IntegratedBounds s.P (Real.exp (-t))
  balance : a.Balance

/-- The mass and error bounds with `mass`, `transitionError`. -/
structure MassAndErrorBounds (a : ChargeTerms) (η w : ℝ) : Prop where
  mass : a.mass ≤ volumeTarget + η * w
  transitionError : a.transitionError ≤ η * w

/-- The small integrals with `action`, `clamp`, `asd`. -/
structure SmallIntegrals (a : ChargeTerms) (w : ℝ) : Prop where
  action : a.action ≤ w
  clamp : a.clamp ≤ w / 2
  asd : a.asd ≤ w

end ChargeTerms

venues X E

/-- Collect the curvature, charge, cutoff, and error integrals for one configuration. -/
def entry (b : HybridGeometry X) (o : Orientation X) (q : Equation X)
    (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (d r : X → ℝ) (ρ : ℝ) : ChargeTerms where
  mass := ∫ x, b.energyCutoff x ∂b.g.volumeMeasure
  heat := heatFlux q z
  transitionError := ∫ x, d x ∂b.g.volumeMeasure
  action := actionIntegral b q B z
  loss := orbitDistanceIntegral b q z
  clamp := regularOrbitIntegral b q z
  transition := transitionIntegral b q z r ρ
  sdB := ∫ x, ‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure
  sdH := ∫ x, ‖DualityComponents.partH (q.Fplus B z.A x)‖ ^ 2 ∂q.metric.volumeMeasure
  asd := ∫ x, ‖q.Fminus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure
  cw i := o.integralForm univ (chernWeil B.adjointGaugeBundle z.A i)

end Yamabe.Localization.Energy.Bootstrap

end

end ExoticFourSphere
