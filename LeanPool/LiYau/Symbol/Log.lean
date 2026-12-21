/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Heat
public import LeanPool.LiYau.Vector.Log
public import LeanPool.LiYau.Symbol.Metric
public import LeanPool.LiYau.BG.Poincare

/-! # Classical logarithmic derivatives for the symbol form -/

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


theorem log_energy (c : CMDiff ∞ f) (j : ∀ x, 0 < f x) (x : X) :
    A.pair (log ∘ f) (log ∘ f) x = A.pair f f x / f x ^ 2 := by
  have d : CMDiff ∞ (log ∘ f) := fun y =>
    (Real.contDiffAt_log.mpr (j y).ne').contMDiffAt.comp y (c y)
  change VectorForm.horizontal (A.grad d) (log ∘ f) x = _
  rw [horizontal_log _ (c x) (j x)]
  change A.pair (log ∘ f) f x / _ = _
  rw [A.pair_comm]
  change VectorForm.horizontal (A.grad c) (log ∘ f) x / _ = _
  rw [horizontal_log _ (c x) (j x),div_div, sq]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {D : FormData μ F} {h : D.IsDirichlet}
open FormData FormData.IsDirichlet
variable {A}

variable [SigmaFinite μ] [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {t α β : ℝ}
  (K : h.Kernel p)
open FormData.IsDirichlet.Kernel
include K in
omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem average_pos (ht : 0 < t) (c : Continuous f) (k : HasCompactSupport f)
    (j : ∀ x, 0 ≤ f x) (m : (∫ y, f y ∂μ) = 1) (x : X) :
    0 < ∫ y, p t x y * f y ∂μ := by
  have q : Continuous (p t x) :=
    (K.spatial _ ht).comp (continuous_const.prodMk continuous_id)
  have i := (q.mul c).integrable_of_hasCompactSupport (μ:=μ) k.mul_left
  have w (y : X) := mul_nonneg (K.pos _ ht x y).le (j y)
  refine lt_of_le_of_ne (integral_nonneg w) fun z => ?_
  have e := (integral_eq_zero_iff_of_nonneg w i).mp z.symm
  have a : f =ᵐ[μ] 0 := by
    filter_upwards [e] with y hy
    exact (mul_eq_zero.mp hy).resolve_left (K.pos _ ht x y).ne'
  rw [integral_congr_ae a,Pi.zero_def,integral_zero] at m
  exact zero_ne_one m

end DiffusionSymbol
end
end LiYau
