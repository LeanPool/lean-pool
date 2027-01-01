/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import LeanPool.LiYau.Vector.Approx

/-! # Absolute continuity of the compact coordinate envelope along a path -/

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

variable {n : ℕ} {A : X → X}

omit [InnerProductSpace ℝ F] in
theorem branch_lip (k : IsCompact K) (c : Continuous φ) (f : X → ℝ)
    (j : ∀ x, A x ∈ K) (m : ∀ x, IsMaxOn (branch f (cost φ) n x) K (A x)) :
    ∃ B : NNReal, ∀ x ∈ K, ∀ y ∈ K,
      dist (branch f (cost φ) n x (A x)) (branch f (cost φ) n y (A y)) ≤
        B * dist (φ x) (φ y) := by
  obtain ⟨C,h⟩ := k.exists_bound_of_continuousOn c.continuousOn
  let B : NNReal := ⟨n * (4 * |C|),by positivity⟩
  have q (z w) (hz : z ∈ K) (hw : w ∈ K) : ‖φ z - φ w‖ ≤ 2 * |C| :=
    (norm_sub_le _ _).trans (by linarith [h z hz,h w hw,le_abs_self C])
  have t (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      branch f (cost φ) n x (A x) - branch f (cost φ) n y (A y) ≤
        B * dist (φ x) (φ y) := by
    refine le_trans (sub_le_sub_left (m y (j x)) _) ?_
    have l := (abs_le.mp (abs_dist_sub_le (φ x) (φ y) (φ (A x)))).1
    rw [dist_eq_norm (φ x) (φ (A x)),dist_eq_norm (φ y) (φ (A x))] at l
    have d := mul_le_mul
      (show ‖φ y - φ (A x)‖ - ‖φ x - φ (A x)‖ ≤ dist (φ x) (φ y) by linarith)
      (show ‖φ y - φ (A x)‖ + ‖φ x - φ (A x)‖ ≤ 4 * |C| by
        linarith [q y _ hy (j x),q x _ hx (j x)]) (by positivity) dist_nonneg
    rw [show (B:ℝ) = n * (4 * |C|) from rfl]
    simp only [branch,cost]
    linarith [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) n)]
  refine ⟨B,fun x hx y hy => ?_⟩
  rw [Real.dist_eq]
  have r := t y hy x hx
  rw [dist_comm (φ y)] at r
  exact abs_le.mpr ⟨by linarith,t x hx y hy⟩
omit [InnerProductSpace ℝ F] in
theorem envelope_ac (k : IsCompact K) (c : Continuous φ) (f : X → ℝ)
    (j : ∀ x, A x ∈ K) (m : ∀ x, IsMaxOn (branch f (cost φ) n x) K (A x))
    (i : InjOn φ K) (l : MapsTo γ (uIcc a b) K)
    (h : AbsolutelyContinuousOnInterval (φ ∘ γ) a b) :
    AbsolutelyContinuousOnInterval (fun t => branch f (cost φ) n (γ t) (A (γ t))) a b := by
  let : Nonempty X := ⟨γ 0⟩
  let G := fun z => branch f (cost φ) n z (A z)
  obtain ⟨B,r⟩ := branch_lip k c f j m
  have p : LipschitzOnWith B (G ∘ Function.invFunOn φ K) (φ '' K) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [Function.comp_apply,Function.comp_apply,i.leftInvOn_invFunOn hx,i.leftInvOn_invFunOn hy]
    exact r x hx y hy
  apply (p.comp_absolutelyContinuousOnInterval (fun t ht => mem_image_of_mem φ (l ht)) h).congr
  intro t ht
  simp only [Function.comp_apply,i.leftInvOn_invFunOn (l ht),G]

end VectorForm
end
end LiYau
