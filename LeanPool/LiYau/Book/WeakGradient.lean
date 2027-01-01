/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import LeanPool.LiYau.Book.Mollify
public import LeanPool.LiYau.Book.Limit

/-! # Weak Euclidean gradients commute with smooth averaging -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal ContDiff
namespace LiYau.Book.Sobolev
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

variable {u : E → ℝ} {G : E → E} {η : E → ℝ}

/-- The directional integration-by-parts identity defining the weak gradient. -/
def WeakGradient (u : E → ℝ) (G : E → E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : E,
    (∫ x, φ x * inner ℝ (G x) v) = ∫ x, fderiv ℝ φ x (-v) * u x

/-- The `L²` pairs represented by a smooth compactly supported function and its gradient. -/
def TestPairs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Set (Lp ℝ 2 (volume : Measure E) × Lp E 2 (volume : Measure E)) :=
  {p | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ⇑p.1 =ᵐ[volume] f ∧ ⇑p.2 =ᵐ[volume] gradient f}

variable {F₀ : E → ℝ}
theorem formula (c : MemLp F₀ 2 volume) (p : ContDiff ℝ ∞ η) (k : HasCompactSupport η) (x v : E) :
    fderiv ℝ (average F₀ η) x v =
      ∫ u, fderiv ℝ (fun y => η (x-y)) u (-v) * F₀ u := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip
  have e := k.hasFDerivAt_convolution_right L (c.locallyIntegrable (by norm_num))
    (p.of_le (by simp)) x (μ := volume)
  have j := (k.fderiv ℝ).convolutionExists_right (ContinuousLinearMap.precompR E L)
    ((c.locallyIntegrable (by norm_num))) (p.continuous_fderiv (by simp)) x
  unfold average
  change fderiv ℝ (convolution F₀ η L volume) x v = _
  rw [e.fderiv,convolution,ContinuousLinearMap.integral_apply j]
  apply integral_congr_ae
  filter_upwards with u
  have a := (p.differentiable (by simp) (x-u)).hasFDerivAt.comp u
    ((hasFDerivAt_const (𝕜 := ℝ) x u).sub (hasFDerivAt_id (𝕜 := ℝ) u))
  change (fderiv ℝ η (x-u) v) * F₀ u =
    fderiv ℝ (η ∘ (fun y => x - y)) u (-v) * F₀ u
  rw [mul_comm,a.fderiv]
  simp [mul_comm]


theorem WeakGradient.smooth (h : WeakGradient u G)
    (a : MemLp u 2 volume) (b : MemLp G 2 volume)
    (p : ContDiff ℝ ∞ η) (k : HasCompactSupport η) :
    gradient (average u η) = average G η := by
  ext x
  apply ext_inner_right ℝ
  intro v
  have i : Integrable (fun z => η (x-z) • G z) volume :=
    k.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (b.locallyIntegrable (by norm_num)) p.continuous x
  rw [← InnerProductSpace.toDual_apply_apply,gradient,LinearIsometryEquiv.apply_symm_apply,
    formula a p k,average_eq,real_inner_comm,← integral_inner i]
  simp only [real_inner_smul_right]
  simp_rw [real_inner_comm _ v]
  exact (h _ (p.comp (contDiff_const.sub contDiff_id))
    (k.comp_homeomorph (Homeomorph.subLeft x)) v).symm

end
end LiYau.Book.Sobolev
