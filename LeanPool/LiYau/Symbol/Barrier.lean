/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.EvolveTime
public import LeanPool.LiYau.Symbol.Majorant
public import LeanPool.LiYau.Symbol.OpTime
public import LeanPool.LiYau.Symbol.Linear

/-! # Heat barriers for bounded subsolutions -/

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
variable [BorelSpace X] [μ.Regular] [CompleteSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
namespace Comparison
variable {w v : X → ℝ} {M B : ℝ} {u : ℝ → X → ℝ} {a t r : ℝ} {J : Set ℝ}
include s
open Curvature
variable [I.Boundaryless] (d : A.SubunitDistance)
include d
variable {A} {p : ℝ → X → X → ℝ} (K : (A.dirichlet s).Kernel p) (q : SmoothKernel I p)
include K q

omit d K q [CompleteSpace X] [μ.Regular] in
omit [I.Boundaryless] in
theorem op_const (A : DiffusionSymbol I X) (r : ℝ) :
    A.operator s (fun _ => r) = 0 := by
  ext x
  obtain ⟨V,W,B,e⟩ := A.op_mixed s x
  rw [e _ contMDiff_const]
  have z (v : Field I X) : VectorForm.horizontal v (fun _ => r) = 0 := by
    ext; simp [VectorForm.horizontal,mvfderiv_const]
  simp [z,VectorForm.horizontal,mvfderiv_const,mvfderiv_zero]

omit d q [CompleteSpace X] [I.Boundaryless] in
theorem barrier_square (c : CMDiff ∞ f) (k : HasCompactSupport f)
    (b : ∀ x, |f x| ≤ 1) (M : ℝ) :
    ∃ B : ℝ, ∀ t > 0, (∀ x, (M * evolve μ p f t x)^2 ≤ M^2) ∧
      Integrable (fun x => (M * evolve μ p f t x)^2) μ ∧
      (∫ x, (M * evolve μ p f t x)^2 ∂μ) ≤ B := by
  have := s.full
  have m := c.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) k
  refine ⟨M^2 * ‖m.toLp f‖^2,fun t ht => ⟨fun x => ?_,?_⟩⟩
  · rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (by simpa [evolve] using pow_le_pow_left₀ (abs_nonneg _) (K.pair_bound m b ht x) 2)
  obtain ⟨i,e⟩ := FormData.sq_L2 _ (K.pair_version m ht)
  simp_rw [mul_pow]
  refine ⟨i.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (e.trans_le (pow_le_pow_left₀ (norm_nonneg _)
    ((A.dirichlet s).heat_contract _ _) _)) (sq_nonneg _)

end Comparison
end DiffusionSymbol
end
end LiYau
