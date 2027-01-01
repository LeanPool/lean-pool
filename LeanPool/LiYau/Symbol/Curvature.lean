/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.BG

/-! # Curvature parameters and the uniform same-ball estimate -/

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

/-- The dimension factor in the generalized curvature-dimension estimate. -/
def dimensionFactor (κ ρ₂ : ℝ) := 1 + 3*κ/(2*ρ₂)

variable {κ ρ₁ ρ₂ : ℝ}

omit s K d q [CompleteSpace X] [I.Boundaryless] [IsManifold I ∞ X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ E]
    [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem dimensionFactor_ge (j : 0 ≤ κ) (w : 0 < ρ₂) : 1 ≤ dimensionFactor κ ρ₂ :=
  le_add_of_nonneg_right (by positivity)

/-- The constants M and δ do not depend on ρ₁. Only the additive term does. -/
theorem bg_curvature (j : 0 ≤ κ) (w : 0 < ρ₂) (n : 0 < N)
    (l : A.ClassicalBG μ p (dimensionFactor κ ρ₂) N (max 0 (-ρ₁))) :
    let b := dimensionFactor κ ρ₂
    0 < BG.A b N ∧ 1 ≤ BG.delta b ∧
      A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) := by
  have a := dimensionFactor_ge j w
  have z := BG.delta_one a
  exact ⟨mul_pos (zero_lt_one.trans_le z) (BG.cost_pos a n),z,
    bg_li_yau s d q K a n (le_max_left _ _) l⟩

theorem bg_uniform (j : 0 ≤ κ) (w : 0 < ρ₂) (n : 0 < N) (v : 0 ≤ ρ₁)
    (l : A.ClassicalBG μ p (dimensionFactor κ ρ₂) N (max 0 (-ρ₁)))
    {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let b := dimensionFactor κ ρ₂
    let C := ballConstant (BG.A b N) (BG.delta b) (thetaA (BG.A b N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * ∫ x in ball o r, √(A.pair f f x) ∂μ := by
  simpa [max_eq_left (neg_nonpos.mpr v)] using
    bg_poincare s d q K (dimensionFactor_ge j w) n (le_max_left _ _) l hr c

end DiffusionSymbol
end
end LiYau
