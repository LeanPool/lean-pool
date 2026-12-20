/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice
meta import LeanPoolLinters.Challenge

/-! # The sharp entropy price of two prescribed harmonics -/

challenge_pair

open Filter MeasureTheory ProbabilityTheory InformationTheory C201.AppendixB
open C201.AppendixB.Path.Bridge C201.AppendixB.Selector.Common.Restart
open scoped ENNReal NNReal Topology

/-- Exponential-clock cosine observation of the symmetric path experiment agrees with the
forward measurement. -/
public theorem problem_torusDurationClockCorrelation_eq_forward :
    ∀ {d : ℕ} (period : Fin d → ℝ) (vis : Fin d)
      (P : Measure (TorusLiftedTrajectory period)) [IsProbabilityMeasure P] (n : ℕ),
      torusDurationClockCorrelation period vis P n =
        physicalFrontierCorrelation ((expMeasure 1).compProd (torusDurationForwardKernel period P))
          n (fun tp => torusVisibleDisplacement period vis tp.2) :=
  _root_.C201.AppendixB.torusDurationClockCorrelation_eq_forward

/-- The state space is the compact connected product of the actual circles. -/
public theorem problem_torus :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {p : State d}
      {vis : Fin d} (_A : GeneratorLaw Ω p vis),
      CompactSpace (LiftedPathTorus p) ∧ ConnectedSpace (LiftedPathTorus p) :=
  _root_.C201.AppendixB.GeneratorLaw.torus

/-- Equation (11), the signed full-path weighted displacement estimate in clock units. -/
public theorem problem_weighted :
    ∀ {Ω : Type*} [_mΩ : MeasurableSpace Ω] {d : ℕ}
      {p : State d} {vis : Fin d} (A : GeneratorLaw Ω p vis) (s : ℝ≥0),
      torusPathWeightedMoment p vis (torusDurationLaw p A.law s) ≤ 2 * A.m * (s : ℝ) :=
  _root_.C201.AppendixB.GeneratorLaw.weighted

/-- The fixed-window path KL divergence against actual reversal is bounded by duration times the
entropy rate. -/
public theorem problem_entropy :
    ∀ {Ω : Type*} [_mΩ : MeasurableSpace Ω] {d : ℕ}
      {p : State d} {vis : Fin d} (A : GeneratorLaw Ω p vis) (h : ℝ≥0) (_hh : 0 < h),
      klDiv (torusDurationLaw p A.law h)
        ((torusDurationLaw p A.law h).map (reverseTorusLiftedPath p)) ≤
        ENNReal.ofReal (A.σ * (h : ℝ)) :=
  _root_.C201.AppendixB.GeneratorLaw.entropy

/-- The normalized observations and cost lie in the closed convex upper epigraph. -/
public theorem problem_epigraph :
    ∀ {Ω : Type*} [_mΩ : MeasurableSpace Ω] {d : ℕ}
      {p : State d} {vis : Fin d} (A : GeneratorLaw Ω p vis),
      0 < A.m ∧
      ((1 - A.C 1) / A.m, (1 - A.C 2) / A.m,
        A.σ / A.m) ∈ frontierEpigraph :=
  _root_.C201.AppendixB.GeneratorLaw.epigraph

/-- The universal price lower bound permits varying dimensions, periods and probability spaces. -/
public theorem problem_compatible_liminf :
    ∀ {J : Type*} {f : Filter J} [NeBot f] [f.IsCountablyGenerated]
      {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)] {d : J → ℕ}
      {p : ∀ j, State (d j)} {vis : ∀ j, Fin (d j)}
      (A : ∀ j, GeneratorLaw (Ω j) (p j) (vis j)) {r : ℝ}
      (_hm : Tendsto (fun j => (A j).m) f (𝓝 0))
      (_h₁ : ∀ᶠ j in f, (A j).C 1 = (1 + (A j).m)⁻¹)
      (_h₂ : Tendsto (fun j => (1 - (A j).C 2) / (A j).m) f (𝓝 r)),
      lowerFrontier r ≤ liminf (fun j => ENNReal.ofReal ((A j).σ / (A j).m)) f :=
  _root_.C201.AppendixB.compatible_liminf

/-- The exact prescribed-observation infimum converges to the frontier, with smooth three-torus
witnesses. -/
public theorem problem_appendixB_sharp_price :
    ∀ {A : Type*} {f : Filter A} {m C₁ C₂ : A → ℝ} {r : ℝ}
      (_hr : 0 < r) (_hr4 : r < 4) (_hm : Tendsto m f (𝓝 0)) (_hp : ∀ᶠ i in f, 0 < m i)
      (_hC₁ : ∀ᶠ i in f, C₁ i = (1 + m i)⁻¹)
      (_hC₂ : Tendsto (fun i => (1 - C₂ i) / m i) f (𝓝 r)),
      lowerFrontier r ≠ ⊤ ∧
      (∀ᶠ i in f, (compatibleRates (m i) (C₁ i, C₂ i)).Nonempty ∧
        BddBelow (compatibleRates (m i) (C₁ i, C₂ i))) ∧
      Tendsto (fun i => compatiblePrice (m i) (C₁ i, C₂ i)) f (𝓝 (lowerFrontier r).toReal) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f,
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : GeneratorLaw Ω Actual.p 0),
          Q.Regular ∧ Q.m = m i ∧ Q.C 1 = C₁ i ∧ Q.C 2 = C₂ i ∧
            Q.σ / Q.m ≤ (lowerFrontier r).toReal + ε :=
  _root_.C201.AppendixB.appendixB_sharp_price
