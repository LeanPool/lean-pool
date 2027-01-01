/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.FiniteHeat
public import LeanPool.LiYau.Symbol.Corollaries
public import LeanPool.LiYau.Form.IntrinsicA

/-! # Stochastic completeness from generalized CD and finite vertical energy -/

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
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (mass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
  (w : A.GradientBounds Z μ p)
include mass j cd n y k w

/-- Finite energy of the heat evolution in the indicated auxiliary symbol. -/
def VerticalEnergy (Z : DiffusionSymbol I X) (μ : Measure X) (p : ℝ → X → X → ℝ) :=
  ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
    FiniteSize μ (fun r => Z.pair (evolve μ p f r) (evolve μ p f r))

omit mass k in
theorem classical_of_energy (v : Z.VerticalEnergy μ p) :
    A.ClassicalBG μ p (dimensionFactor κ ρ) N (max 0 (-ρ₁)) := by
  have := s.locallyFinite
  intro t i _ f c l b m u x
  have H : A.HeatEnergy Z μ (evolve μ p f) :=
    ⟨finite_horizontal s K q c l,v f c l,finite_time s K c l⟩
  have L := bg_two_of s d q K j
    (Curvature.Calculus.lower_curvature cd (le_max_right 0 (-ρ₁))) n y
    (Or.inr H) w c l b m i x
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (Z.pair_nonneg _ _))).trans L

omit mass in
theorem conservative_of_energy (v : Z.VerticalEnergy μ p) :
    ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1 := by
  have := s.locallyFinite
  have := s.full
  obtain ⟨a,l,h⟩ := bg_curvature s d q K k y n (classical_of_energy s d q K j cd n y w v)
  have e := A.isClosure s
  intro t ht x
  exact K.conservative _ e.dominant (e.intrinsic s d) a
    (mul_nonneg a.le (le_max_left _ _)) (zero_lt_one.trans_le l)
    ((pointwise_iff K e q.rows).mp h) ht x
end DiffusionSymbol
end
end LiYau
