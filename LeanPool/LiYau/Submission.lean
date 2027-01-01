/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.LiYau.AcrossSpaces
public import LeanPool.LiYau.MainTheorems
meta import LeanPoolLinters.Challenge

/-! # Li–Yau inequalities on Dirichlet spaces -/

open Set MeasureTheory Filter Metric Real
open LiYau LiYau.FormData.IsDirichlet LiYau.Horizontal LiYau.ScaleTest
open scoped ENNReal NNReal Topology Manifold ContDiff

challenge_pair

public theorem problem_A_gaussian :
    ∀
    {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {𝓔 : FormData μ F}
    [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [μ.Regular] (h : 𝓔.IsDirichlet)
    [SigmaFinite μ] (d : h.EnergyDominant) (_ : h.Intrinsic d)
    [CompleteSpace X] [μ.IsOpenPosMeasure]
    {p : ℝ → X → X → ℝ} (_ : h.Kernel p)
    {t A Λ δ ε : ℝ}
    (_ : 0 < A) (_ : 0 ≤ Λ) (_ : 0 < δ) (_ : h.HasLY d p A Λ δ)
    (_ : 0 < ε) (_ : 0 < t) (x y : X),
    let V := Real.sqrt ((μ (ball x (√t))).toReal * (μ (ball y (√t))).toReal)
    let C := max (A / (2 * δ) + 1 / δ) (δ / 2)
    (2 * thetaA A) ^ (A / δ) * exp (-(A / (2 * δ))) / 4 / V *
      exp (-(C * Λ * t) - C * (dist x y ^ 2 / t)) ≤ p t x y ∧
    p t x y ≤ GaussianKernel.CUeps A δ ε / V *
      exp (ε * Λ * t - dist x y ^ 2 / ((4 + ε) * t)) :=
  _root_.LiYau.Main.A_gaussian

public theorem problem_B_semigroup_with_domain :
    ∀
    {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {𝓔 : FormData μ F}
    [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [μ.Regular] (h : 𝓔.IsDirichlet)
    [SigmaFinite μ] (d : h.EnergyDominant) (_ : h.Intrinsic d)
    [CompleteSpace X] [μ.IsOpenPosMeasure]
    {p : ℝ → X → X → ℝ} (_ : h.Kernel p)
    {t : ℝ} {f : X → ℝ} {A Λ δ : ℝ} {a : F}
    (_ : 0 < A) (_ : 0 ≤ Λ) (_ : 0 < δ) (_ : h.HasLY d p A Λ δ)
    (_ : 0 < t) (_ : ⇑(𝓔.j a) =ᵐ[μ] f),
    𝓔.LocalDomain univ f ∧
    𝓔.LocalDomain univ (fun z => ∫ y, p t z y * f y ∂μ) ∧
    ∀ᵐ x ∂μ, ENNReal.ofReal (Real.sqrt (h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x)) ≤
      ENNReal.ofReal (CBmain A δ (thetaA A) * Real.exp (CBmain A δ (thetaA A) * (Λ * t))) *
        ∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (Real.sqrt (h.localGamma d f y)) ∂μ :=
  _root_.LiYau.Main.B_semigroup_with_domain

public theorem problem_C :
    ∀
    {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {𝓔 : FormData μ F}
    [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [μ.Regular] (h : 𝓔.IsDirichlet)
    [SigmaFinite μ] (d : h.EnergyDominant) (_m : h.Intrinsic d)
    [CompleteSpace X] [μ.IsOpenPosMeasure]
    {p : ℝ → X → X → ℝ} (_K : h.Kernel p)
    (S : Set ℝ),
    (h.UniformLY d p S ↔ h.UniformElliptic d S) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasWBE d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasGGB d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasQBE d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasQBE2 d p)) :=
  _root_.LiYau.Main.C

public theorem problem_D :
    ∀
    {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {𝓔 : FormData μ F}
    [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [μ.Regular] (h : 𝓔.IsDirichlet)
    [SigmaFinite μ] (d : h.EnergyDominant) (m : h.Intrinsic d)
    [CompleteSpace X] [μ.IsOpenPosMeasure]
    {p : ℝ → X → X → ℝ} (_K : h.Kernel p)
    (S : Set ℝ),
    letI : ProperSpace X := h.intrinsic_proper d m
    (h.UniformLY d p S ↔ h.UniformHub d S) ∧
    (h.UniformLY d p S ↔ h.UniformHG d S) ∧
    (h.UniformLY d p S ↔ h.UniformLocalLY d S) :=
  _root_.LiYau.Main.D

public theorem problem_CD_family :
    ∀ (S : Set ScaleTest),
    (LY S ↔ WithDoubling S Elliptic) ∧
    (LY S ↔ WithDoubling S Smooth) ∧
    (LY S ↔ WithDoubling S Essential) ∧
    (LY S ↔ WithDoubling S Gaussian) ∧
    (LY S ↔ WithDoubling S First) ∧
    (LY S ↔ WithDoubling S Square) ∧
    (LY S ↔ Hub S) ∧ (LY S ↔ HG S) ∧ (LY S ↔ LocalLY S) :=
  _root_.LiYau.Main.CD_family

public theorem problem_E :
    ∀
    {W H G ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [Fintype ι] {V : ι → GroupLieAlgebra I G}
    [MeasurableSpace G] [BorelSpace G] [I.Boundaryless] [IsTopologicalGroup G]
    [FiniteDimensional ℝ W] [LocallyCompactSpace G] [SecondCountableTopology G]
    [PreconnectedSpace G] (b : Hormander V) (μ : Measure G) [μ.IsHaarMeasure],
    let : MetricSpace G := b.generates.metric
    PolynomialGrowth μ 1 → ∃ C ≥ (1:ℝ), Hormander.GradientEstimate μ V (fun _ => C) :=
  _root_.LiYau.Main.E

public theorem problem_E_carnot :
    ∀
    {W H G ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [Fintype ι] {V : ι → GroupLieAlgebra I G}
    [MeasurableSpace G] [BorelSpace G] [I.Boundaryless] [IsTopologicalGroup G]
    [FiniteDimensional ℝ W] [LocallyCompactSpace G] [SecondCountableTopology G]
    [SimplyConnectedSpace G] {s : ℕ},
    letI : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    letI : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    ∀ (b : Stratification V s) (μ : Measure G) [μ.IsHaarMeasure],
    let : MetricSpace G := b.hormander.generates.metric
    Hormander.GradientEstimate μ V (fun _ => Kernel.homogeneousCost b.dimension) :=
  _root_.LiYau.Main.E_carnot
