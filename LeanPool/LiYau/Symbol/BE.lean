/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Conservative

/-! # The ordinary finite-dimensional Bakry–Émery condition as a special case -/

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


/-- The diffusion symbol that sends every covector to zero. -/
def trivialSymbol (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] : DiffusionSymbol I X where
  map _ := 0
  symm _ _ _ := by simp
  nonneg _ _ := by simp
  smooth _ _ := Bundle.contMDiff_zeroSection _ _

local notation "Z₀" => trivialSymbol I X
theorem trivial_pair (f g : X → ℝ) : (Z₀).pair f g = fun _ => 0 := by
  ext
  simp [pair,trivialSymbol]

theorem trivial_energy [MeasurableSpace X] (μ : Measure X) (p : ℝ → X → X → ℝ) :
    (Z₀).VerticalEnergy μ p := by
  intro f _ _ a t _ _
  refine ⟨0,fun r _ => ?_⟩
  simp [trivial_pair]


variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless] (A)

/-- The classical Bochner inequality, with curvature lower bound ρ₁. -/
def BakryEmery (ρ₁ N : ℝ) :=
  ∀ f : X → ℝ, CMDiff ∞ f → ∀ x,
    (A.operator s f x)^2/N + ρ₁ * A.pair f f x ≤
      A.operator s (A.pair f f) x / 2 - A.pair f (A.operator s f) x

theorem trivial_commutes : (A.calculus s (Z₀)).Commutes := by
  intro f _
  change A.pair f ((Z₀).pair f f) = (Z₀).pair f _
  rw [trivial_pair,trivial_pair]
  ext x
  change mvfderiv I (fun _ : X => (0:ℝ)) x _ = 0
  rw [show (fun _ : X => (0:ℝ)) = 0 from rfl, mvfderiv_zero]
  rfl

variable {A}
theorem ordinary_cd {ρ₁ N : ℝ} (l : A.BakryEmery s ρ₁ N) :
    (A.calculus s (Z₀)).CD (-ρ₁) 1 0 N := by
  intro f c x r _
  simpa only [Curvature.Calculus.iter,calculus,trivial_pair,Comparison.op_const,Pi.zero_apply,
    neg_neg,zero_div,sub_zero,mul_zero,add_zero] using l f c x
end DiffusionSymbol
end
end LiYau
