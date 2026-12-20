/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeFrontierCorrectionChart

/-! Keep the positive support of the finite approximation and reserve a correction mass. -/
@[expose] public section

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace C201.AppendixB.Selector.Chart

/-- Forms the two harmonic moments of a weighted family of frontier generators. -/
def value {ι : Type*} [Fintype ι] (g : ι → FrontierGenerator) (w : ι → ℝ) : Plane :=
  (∑ i, w i * (frontierVector (g i)).1, ∑ i, w i * (frontierVector (g i)).2.1)

/-- Forms the weighted sum of costs for a finite family of frontier generators. -/
def energy {ι : Type*} [Fintype ι] (g : ι → FrontierGenerator) (w : ι → ℝ) : ℝ :=
  ∑ i, w i * (frontierVector (g i)).2.2

variable {ι : Type*} [Fintype ι]

private theorem support_sum (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i : { i // 0 < w i }, w i.val * v i.val) = ∑ i, w i * v i := by
  have hz : ∑ i : { i // ¬0 < w i }, w i.val * v i.val = 0 :=
    Finset.sum_eq_zero
      (fun i _ => by rw [le_antisymm (not_lt.mp i.property) (hw _), zero_mul])
  simpa only [hz, add_zero] using
    Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i) (fun i => w i * v i)

theorem positive_base {r R E : ℝ} (hr : 0 < r) (hr4 : r < 4) (hR : 0 < R) (hE : 0 < E) :
    ∃ (I : Type) (_ : Fintype I) (g : I → FrontierGenerator) (w : I → ℝ),
      (∀ i, 0 < w i) ∧
        (∑ i, w i = 1) ∧
          value g w ∈ closedBall ((1 : ℝ), r) R ∧ energy g w < (lowerFrontier r).toReal + E := by
  obtain ⟨I, fi, w, g, hw, hw1, hx, hy, hc⟩ :=
    lowerFrontier_finite_near_optimal hr hr4 (lt_min hR hE)
  let : Fintype I := fi
  refine
    ⟨{ i // 0 < w i }, inferInstance, fun i => g i.val, fun i => w i.val, fun i => i.property,
      ?_, ?_, ?_⟩
  · simpa only [mul_one, hw1] using support_sum w (fun _ => 1) hw
  · simp only [value, mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
    rw [support_sum w (fun i => (frontierVector (g i)).1) hw,
      support_sum w (fun i => (frontierVector (g i)).2.1) hw]
    exact ⟨hx.le.trans (min_le_left _ _), hy.le.trans (min_le_left _ _)⟩
  · unfold energy
    rw [support_sum w (fun i => (frontierVector (g i)).2.2) hw]
    exact hc.trans_le (by gcongr; exact min_le_right _ _)

/-- Computes the correction point whose weight `a` gives the target moment pair. -/
def residual (a : ℝ) (x p : Plane) : Plane :=
  ((p.1 - (1 - a) * x.1) / a, (p.2 - (1 - a) * x.2) / a)

theorem residual_cont (a : ℝ) : Continuous (fun z : Plane × Plane => residual a z.1 z.2) := by
  unfold residual
  fun_prop

theorem residual_radius {a R : ℝ} (ha : 0 < a) (y : Plane) (hR : 0 < R) :
    ∃ t : ℝ,
      0 < t ∧ ∀ x ∈ closedBall y t, ∀ p ∈ closedBall y t, residual a x p ∈ closedBall y R := by
  have h : residual a y y = y := by
    apply Prod.ext <;> simp only [residual] <;> field_simp <;> ring
  have ev : ∀ᶠ z : Plane × Plane in 𝓝 (y, y), residual a z.1 z.2 ∈ closedBall y R :=
    ((residual_cont a).continuousAt (x := (y, y))).eventually
      (by
        change closedBall y R ∈ 𝓝 (residual a y y)
        rw [h]
        exact closedBall_mem_nhds _ hR)
  obtain ⟨t, ht, h'⟩ := nhds_basis_closedBall.mem_iff.mp ev
  exact
    ⟨t, ht, fun x hx p hp =>
      h'
        (show (x, p) ∈ closedBall (y, y) t from by
          simpa only [mem_closedBall, Prod.dist_eq, max_le_iff] using
            And.intro (mem_closedBall.mp hx) (mem_closedBall.mp hp))⟩

/-- Weights the main family by `1 - a` and the three correcting atoms by `a`. -/
def mix (a : ℝ) (w : ι → ℝ) (u : Fin 3 → ℝ) : ι ⊕ Fin 3 → ℝ :=
  Sum.elim (fun i => (1 - a) * w i) (fun i => a * u i)

theorem mix_read (a : ℝ) (w : ι → ℝ) (u : Fin 3 → ℝ) (g : ι → FrontierGenerator)
    (v : FrontierGenerator → ℝ) :
    (∑ i, mix a w u i * v (Sum.elim g frontierCorrectingGenerator i)) =
      (1 - a) * (∑ i, w i * v (g i)) + a * (∑ i, u i * v (frontierCorrectingGenerator i)) :=
  by simp [Fintype.sum_sum_type, mix, Finset.mul_sum, mul_assoc]

end C201.AppendixB.Selector.Chart
