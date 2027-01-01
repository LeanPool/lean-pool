/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Window
public import LeanPool.LiYau.Symbol.Cutoff

/-! # Comparison on a complete manifold with a uniform L² majorant -/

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

theorem majorized (o : IsOpen J) (c : Smooth I J u) (j : Icc a t ⊆ J)
    (p : a ≤ t) (z : ∀ x, u a x ≤ 0)
    (l : ∀ r ∈ Icc a t, ∀ x, timeD u r x ≤ A.operator s (u r) x)
    (b : ∀ r ∈ Icc a t, ∃ w : X → ℝ, Continuous w ∧ (∀ x, u r x ≤ w x) ∧
      (∀ x, w x ^ 2 ≤ M ^ 2) ∧ Integrable (fun x => w x ^ 2) μ ∧ (∫ x, w x ^ 2 ∂μ) ≤ B)
    (x : X) : u t x ≤ 0 := by
  have := s.full
  have e := A.isClosure s
  have m := e.intrinsic s d
  let := (A.dirichlet s).intrinsic_proper e.dominant m
  let φ := potential ∘ u t
  have h : Continuous φ := potential_cont.comp (c.slice (j (right_mem_Icc.mpr p))).continuous
  have y (x) : 0 ≤ φ x := potential_nonneg _
  have v (x) : φ x ≤ potential |M| := by
    obtain ⟨w,_,a,i,_⟩ := b t (right_mem_Icc.mpr p)
    exact potential_mono ((a x).trans ((le_abs_self _).trans (sq_le_sq.mp (i x))))
  let C := 2*((2*B + 2*M^2)*(t-a)) + 2*potential |M|
  have r : (∫ y in ball x 1, φ y ∂μ) ≤ 0 := by
    have H : Tendsto (fun r : ℝ => C*r^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun r : ℝ => C*r^2) by fun_prop).continuousWithinAt
        (x:=0) (s:=Ioi 0) |>.tendsto
    apply ge_of_tendsto H
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨g,i,k,q,hg⟩ := e.cutoff_test m x hr M B
    have a' := window A s o c j p z l i k (B:=(2*B + 2*M^2)*r^2) (by
      intro r hr
      obtain ⟨w,a,b,v,i,t⟩ := b r hr
      exact ⟨w,a,b,q w a v i t⟩)
    have f := hg φ h y _ v
    unfold C
    unfold φ at f ⊢
    simp only [Function.comp_apply] at f ⊢
    linarith only [a',f]
  have i : IntegrableOn φ (ball x 1) μ :=
    (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have q := (integral_eq_zero_iff_of_nonneg y i).mp (le_antisymm r (integral_nonneg y))
  have a' : φ x = 0 := Measure.eqOn_of_ae_eq q h.continuousOn continuousOn_const
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) (mem_ball_self one_pos)
  exact le_of_not_gt fun j => (potential_pos j).ne' a'

end Comparison
end DiffusionSymbol
end
end LiYau
