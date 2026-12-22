/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PIKernel
public import LeanPool.LiYau.Form.AverageSlope
public import LeanPool.LiYau.Form.GeneratorChain
public import LeanPool.LiYau.RevCut
public import LeanPool.LiYau.CutTransition

/-! # Cutoff calculus for an intrinsic kernel -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p)
namespace Kernel
open LiYau.Interval
variable [CompleteSpace X] [Nonempty X]

/-- The cutoff-kernel data built from the intrinsic heat kernel and its row bound. -/
def intrinsicCut (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : CutKernel X := by
  let a := transition_bounds.choose
  let b := transition_bounds.choose_spec.choose
  have ha : ∀ t, |deriv transition t| ≤ a := transition_bounds.choose_spec.choose_spec.1
  have hb : ∀ t, |deriv (deriv transition) t| ≤ b := transition_bounds.choose_spec.choose_spec.2
  have c : ContDiff ℝ 1 (deriv transition) := transition_smooth.deriv'
  have chain {f : X → ℝ} {M N : ℝ} (l : D.GeneratorBound f M)
      (j : ∀ᵐ x ∂μ, h.localGamma d f x ≤ N) :=
    h.generator_chain d l j (transition_zero (by norm_num)) transition_deriv_zero
      (fun r => (transition_smooth.differentiable (by norm_num) r).hasDerivAt)
      (fun r => (c.differentiable (by norm_num) r).hasDerivAt) (c.continuous_deriv le_rfl) ha hb
  have J := K.intrinsicHeat_kernel h d m
  refine {
    toPIKernel := K.intrinsicPI h d m B
    Θ := transition
    Θ_cont := transition_smooth.continuous
    Θ_zero := fun _ h => transition_zero h
    Θ_one := fun _ h => transition_one h
    Θ_range := fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    aΘ := a
    bΘ := b
    aΘ_nonneg := (abs_nonneg _).trans (ha 0)
    bΘ_nonneg := (abs_nonneg _).trans (hb 0)
    avg_dom := ?_
    grad_avg := ?_
    lap_comp := fun _ _ _ l j _ => (chain l j).1
    Γ_comp := fun _ _ _ l j => (chain l j).2 }
  · intro f cf k s hs M i
    have r : MemLp f 2 μ := cf.memLp_of_hasCompactSupport k
    exact J.avg_dom r.coeFn_toLp hs i
  intro f cf k _ _ s hs M i
  have r : MemLp f 2 μ := cf.memLp_of_hasCompactSupport k
  exact J.grad_avg d r.coeFn_toLp hs i

end Kernel
end IsDirichlet
end
end LiYau.FormData
