/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.EnergyTest
public import LeanPool.LiYau.Symbol.Integral

/-! # Evolution inequality for a compactly supported spatial cutoff -/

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
variable [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
namespace Comparison
variable {w v : X → ℝ} {M B : ℝ} {u : ℝ → X → ℝ} {a t r : ℝ} {J : Set ℝ}
include s
open Curvature

theorem window_positive (o : IsOpen J) (c : Smooth I J u) (j : Icc a t ⊆ J)
    (p : a ≤ t) (z : ∀ x, u a x ≤ 0)
    (l : ∀ r ∈ Icc a t, ∀ x, 0 < u r x → timeD u r x ≤ A.operator s (u r) x)
    (d : CMDiff ∞ g) (k : HasCompactSupport g)
    (b : ∀ r ∈ Icc a t, ∃ w : X → ℝ, Continuous w ∧ (∀ x, u r x ≤ w x) ∧
      (∫ x, w x ^ 2 * A.pair g g x ∂μ) ≤ B) :
    (∫ x, potential (u t x) * g x ^ 2 ∂μ) ≤ B * (t-a) := by
  let F := fun r => (∫ x, potential (u r x) * g x ^ 2 ∂μ) - B * (r-a)
  let D := fun r => (∫ x, timeD u r x * (ramp (u r x) * g x ^ 2) ∂μ) - B
  have E (r) (i : r ∈ Icc a t) : HasDerivAt F (D r) r := by
    simpa only [mul_one] using! (potential_time (μ:=μ) o c (j i) d.continuous k).sub
      (((hasDerivAt_id' r).sub_const a).const_mul B)
  have m : AntitoneOn F (Icc a t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Icc _ _)
      (fun r hr => (E r hr).continuousAt.continuousWithinAt)
      (fun r hr => (E r (interior_subset hr)).hasDerivWithinAt)
    intro r hr
    have i := interior_subset hr
    obtain ⟨w,h,v,y⟩ := b r i
    exact sub_nonpos.mpr ((energy_test_positive A s (c.slice (j i)) d k h v
      (c.time.slice (j i)).continuous (l _ i)).trans y)
  have y := m (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p
  have h : F a = 0 := by simp [F,potential_zero (z _)]
  rw [h] at y
  exact sub_nonpos.mp y

theorem window (o : IsOpen J) (c : Smooth I J u) (j : Icc a t ⊆ J)
    (p : a ≤ t) (z : ∀ x, u a x ≤ 0)
    (l : ∀ r ∈ Icc a t, ∀ x, timeD u r x ≤ A.operator s (u r) x)
    (d : CMDiff ∞ g) (k : HasCompactSupport g)
    (b : ∀ r ∈ Icc a t, ∃ w : X → ℝ, Continuous w ∧ (∀ x, u r x ≤ w x) ∧
      (∫ x, w x ^ 2 * A.pair g g x ∂μ) ≤ B) :
    (∫ x, potential (u t x) * g x ^ 2 ∂μ) ≤ B * (t-a) :=
  window_positive A s o c j p z (fun r hr x _ => l r hr x) d k b

end Comparison
end DiffusionSymbol
end
end LiYau
