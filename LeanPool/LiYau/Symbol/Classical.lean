/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.CD.Positive
public import LeanPool.LiYau.Symbol.CDPositive

/-! # The smooth-data Baudoin–Garofalo estimate from generalized CD -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless] [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ : ℝ}
  (mass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD R ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)

/-- Gradient boundedness from the standing hypotheses of BG17, restricted to
smooth compact data and strictly positive times. No quantitative dependence on
the data, time horizon or curvature parameters is required. -/
def GradientBounds (A Z : DiffusionSymbol I X) (μ : Measure X) (p : ℝ → X → X → ℝ) :=
  ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f → ∀ a T : ℝ, 0 < a → a < T → ∃ M : ℝ,
    ∀ t ∈ Icc a T, ∀ x,
      A.pair (evolve μ p f t) (evolve μ p f t) x ≤ M ∧
      Z.pair (evolve μ p f t) (evolve μ p f t) x ≤ M

include j cd n y

theorem bg_two_of (alt : (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) ∨
    A.HeatEnergy Z μ (evolve μ p f)) (w : A.GradientBounds Z μ p)
    (c : CMDiff ∞ f) (l : HasCompactSupport f) (b : ∀ x, 0 ≤ f x)
    (m : (∫ x, f x ∂μ) = 1) {t : ℝ} (i : 0 < t) (x : X) :
    let u := evolve μ p f
    let g := log ∘ u t
    let r := dimensionFactor κ ρ
    A.pair g g x + (2*ρ/3)*t * Z.pair g g x ≤
      BG.coeff r R t * deriv (fun s => log (u s x)) t + BG.errorTerm r N R t := by
  have := s.locallyFinite
  have e := evolve_smooth (μ:=μ) q c.continuous l
  have v (t) (ht : 0 < t) (z) : 0 < evolve μ p f t z :=
    average_pos K ht c.continuous l b m z
  have u (t) (ht : 0 < t) := evolve_equation s K q c l ht
  obtain ⟨B,h⟩ := data_bound s K c l
  have L : dimensionFactor κ ρ = 1+κ/(2*ρ/3) := by unfold dimensionFactor; field_simp
  exact cd_positive A s e v u j cd n (by positivity : 0 < 2*ρ/3) L (by ring)
    d q K alt h (w f c l) i x

include mass

theorem bg_two (w : A.GradientBounds Z μ p)
    (c : CMDiff ∞ f) (l : HasCompactSupport f) (b : ∀ x, 0 ≤ f x)
    (m : (∫ x, f x ∂μ) = 1) {t : ℝ} (i : 0 < t) (x : X) :
    let u := evolve μ p f
    let g := log ∘ u t
    let r := dimensionFactor κ ρ
    A.pair g g x + (2*ρ/3)*t * Z.pair g g x ≤
      BG.coeff r R t * deriv (fun s => log (u s x)) t + BG.errorTerm r N R t :=
  bg_two_of s d q K j cd n y (Or.inl mass) w c l b m i x

theorem classical_bg (w : A.GradientBounds Z μ p) :
    A.ClassicalBG μ p (dimensionFactor κ ρ) N (max 0 R) := by
  intro t i _ f c l b m u x
  have v := bg_two s d q K mass j
    (Curvature.Calculus.lower_curvature cd (le_max_right 0 R)) n y w c l b m i x
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (Z.pair_nonneg _ _))).trans v

end DiffusionSymbol
end
end LiYau
