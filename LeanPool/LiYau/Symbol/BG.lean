/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Pointwise
public import LeanPool.LiYau.Symbol.Near

/-! # The two Baudoin–Garofalo corollaries for a smooth diffusion symbol -/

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

/-- cor:BG-LY with the quoted estimate restricted to smooth initial data. -/
theorem bg_li_yau (j : 1 ≤ b) (n : 0 < N) (v : 0 ≤ R) (l : A.ClassicalBG μ p b N R) :
    A.PointwiseLY p (BG.A b N) (BG.A b N * R) (BG.delta b) := by
  have := s.locallyFinite
  have := s.full
  have e := A.isClosure s
  exact (pointwise_iff K e q.rows).mpr
    (BG.li_yau _ _ K I (e.intrinsic s d) j n v (semigroup K e q l))

/-- cor:BG-Poincare with both integrals on the same ball. The function only
needs to be smooth in a neighborhood of the closed ball. -/
theorem bg_poincare (j : 1 ≤ b) (n : 0 < N) (v : 0 ≤ R) (l : A.ClassicalBG μ p b N R)
    {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let C := ballConstant (BG.A b N) (BG.delta b) (thetaA (BG.A b N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * exp (C * (√(BG.A b N * R) * r)) * ∫ x in ball o r, √(A.pair f f x) ∂μ := by
  have := s.locallyFinite
  have := s.full
  have e := A.isClosure s
  have m := e.intrinsic s d
  let := (A.dirichlet s).intrinsic_proper e.dominant m
  obtain ⟨i,a⟩ := e.near_compact (isCompact_closedBall o r |>.of_isClosed_subset
    isClosed_closure closure_ball_subset_closedBall) c
  refine (BG.poincare _ _ K I m j n v (semigroup K e q l) hr i).trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae a,ae_restrict_mem measurableSet_ball] with x hx hy
  rw [hx (subset_closure hy)]

end DiffusionSymbol
end
end LiYau
