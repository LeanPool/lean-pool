/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import LeanPool.LiYau.Vector.Subunit
public import LeanPool.LiYau.Compact.Envelope

/-! # Absolute continuity and integration of active smooth lower supports -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}
open LiYau.Envelope
variable {K T : Set X} {L : ι → ℝ} {γ : ℝ → X} {u w : ℝ}
variable {σ : ℝ → ℝ} {a b : ℝ}

theorem ACPath.restrict (p : ACPath V γ σ a b) (e : u ≤ w) (s : Icc u w ⊆ Icc a b) :
    ACPath V γ σ u w := by
  have j : uIcc u w ⊆ uIcc a b := by rwa [uIcc_of_le e,uIcc_of_le p.ordered]
  exact ⟨e,p.continuous.mono s,fun n φ c => (p.ac n φ c).mono j,p.integrable.mono_set j,
    p.speed.mono fun _ h x => h (s x)⟩

theorem ACPath.compare (p : ACPath V γ σ a b) {g : ℝ → ℝ}
    (c : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ t ∈ Icc a b, ∃ f : X → ℝ, CMDiff ∞ f ∧ horizontalPair V f f (γ t) ≤ 1 ∧
      IsLocalMin (g - f ∘ γ) t) :
    g a - g b ≤ ∫ t in a..b, σ t := by
  rw [← neg_sub (g b),← c.integral_deriv_eq_sub,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_mono_ae_restrict p.ordered c.intervalIntegrable_deriv.neg
    p.integrable
  rw [EventuallyLE,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [p.speed,c.ae_differentiableAt] with t e j i
  obtain ⟨f,d,l,m⟩ := h t i
  obtain ⟨r,y,z⟩ := (e i).test d l
  have q := m.hasDerivAt_eq_zero ((j (Icc_subset_uIcc i)).hasDerivAt.sub y)
  simp only [Pi.neg_apply]
  linarith [abs_le.mp z]

end VectorForm
end
end LiYau
