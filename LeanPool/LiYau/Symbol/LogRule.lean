/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Divergence
public import LeanPool.LiYau.Symbol.Log

/-! # The logarithmic chain rule from the smooth weighted divergence identity -/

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
variable (A)
include s

theorem op_log (c : CMDiff ∞ f) (j : ∀ x, 0 < f x) (x : X) :
    A.operator s (log ∘ f) x + A.pair (log ∘ f) (log ∘ f) x = A.operator s f x / f x := by
  have := s.locallyFinite
  let g := log ∘ f
  have d : CMDiff ∞ g := fun y =>
    (Real.contDiffAt_log.mpr (j y).ne').contMDiffAt.comp y (c y)
  let G := (-A.operator s g)*f - A.pair g f
  have C : CMDiff ∞ G := ((A.op_smooth s d).neg.mul c).sub (VectorForm.smooth (A.grad d) c)
  have e : A.operator s f x = -G x := by
    apply A.op_local s isOpen_univ (mem_univ _) c C
    intro b a k _
    have w (y : X) : A.pair f b y = f y * VectorForm.horizontal (A.grad d) b y := by
      change A.pair f b y = f y * A.pair g b y
      rw [A.pair_comm f b,A.pair_comm g b]
      change _ = f y * VectorForm.horizontal (A.grad a) (log ∘ f) y
      rw [horizontal_log _ (c y) (j y),mul_div_cancel₀ _ (j y).ne']
      rfl
    simp_rw [w]
    exact weighted_parts (A.op_adjoint s d) c a k
  have z : A.pair g f x = A.pair f f x / f x := by
    rw [A.pair_comm]
    exact horizontal_log (A.grad c) (c x) (j x)
  rw [A.log_energy c j,e]
  simp only [G,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,z]
  have p := j x
  change A.operator s g x + _ = _
  field_simp
  ring

end DiffusionSymbol
end
end LiYau
