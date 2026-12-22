/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Barrier

/-! # Comparison after subtracting the heat deficit of a smooth cutoff -/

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

theorem deficit (c : Smooth I (Ioi 0) u) (j : 0 < a) (i : a ≤ t)
    (z : ∀ x, u a x ≤ 0) (l : ∀ r ∈ Icc a t, ∀ x, timeD u r x ≤ A.operator s (u r) x)
    (m : 0 ≤ M) (b : ∀ r ∈ Icc a t, ∀ x, u r x ≤ M)
    (h : CMDiff ∞ f) (k : HasCompactSupport f) (v : ∀ x, |f x| ≤ 1) (x : X) :
    u t x + M * evolve μ p f t x + (-M) ≤ 0 := by
  have := s.full
  let w := evolve μ p f
  let F := fun r x => u r x + M*w r x + (-M)
  have e : Smooth I (Ioi 0) w := evolve_smooth q h.continuous k
  have C : Smooth I (Ioi 0) F := fun r hr y =>
    ((c _ hr y).add (contMDiffAt_const.mul (e _ hr y))).add contMDiffAt_const
  have p : Icc a t ⊆ Ioi 0 := fun _ hr => j.trans_le hr.1
  obtain ⟨B,y⟩ := barrier_square s K h k v M
  apply majorized A s d isOpen_Ioi C p i _ _ (M:=M) (B:=B) _ x
  · intro x
    have H : w a x ≤ 1 := (le_abs_self _).trans (K.pair_bound
      (h.continuous.memLp_of_hasCompactSupport k) v j x)
    unfold F
    linarith [z x,mul_le_of_le_one_right m H]
  · intro r hr x
    have g := p hr
    have W : CMDiff ∞ (M • w r) := contMDiff_const.mul (e.slice g)
    have E : timeD F r x = timeD u r x + M * timeD w r x :=
      (((timeD_has (c r g x)).add ((timeD_has (e r g x)).const_mul M)).add_const (-M)).deriv
    rw [E,show F r = (u r + M • w r) + (fun _ => -M) from rfl,
      A.op_add s ((c.slice g).add W) contMDiff_const,op_const s A,
      A.op_add s (c.slice g) W,A.op_scale s M (e.slice g),add_zero,Pi.add_apply,Pi.smul_apply]
    have T : timeD w r = A.operator s (w r) := evolve_equation s K q h k g
    rw [T]
    exact add_le_add (l r hr x) le_rfl
  · intro r hr
    obtain ⟨a',b',c'⟩ := y _ (p hr)
    refine ⟨fun x => M*w r x,continuous_const.mul (e.slice (p hr)).continuous,
      fun x => ?_,a',b',c'⟩
    unfold F
    linarith [b r hr x]

end Comparison
end DiffusionSymbol
end
end LiYau
