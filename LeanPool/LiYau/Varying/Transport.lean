/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Ball

/-! # Transport of a fixed comparison to shrinking cylinders -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {V : ι → VectorForm.Field 𝓘(ℝ, E) E} {W : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → F} {a s t r : ℝ} {x : E} {u : ℝ → F → ℝ}
local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "S" => 𝓘(ℝ,ℝ)

variable {U : Set E} {A : ι → E → ℝ} {B : ι → F → ℝ}

/-- A unit-scale comparison for an earlier caloric value and horizontal gradient at the
center. -/
def Compare (V : ι → VectorForm.Field J E) (A : ι → E → ℝ) (x : E) (D : Set E) (C : ℝ) :=
  ∀ w, Caloric V A w (Icc (-1) 0 ×ˢ D) →
    (∀ z ∈ Icc (-1) 0 ×ˢ D, 0 ≤ w z.1 z.2) →
    ∀ s ∈ Icc (-(1/4:ℝ)) (-(1/16:ℝ)),
      w s x + (∑ i, |VectorForm.horizontal (V i) (w s) x|) ≤ C * w 0 x

theorem Zoom.estimate (d : Zoom V W φ a U) (p : 0 < a) {D : Set E} {C : ℝ}
    (j : ∀ i y, y ∈ U → A i y = a * B i (φ y))
    (h : x ∈ D) (f : D ⊆ U) (l : ∀ y ∈ D, duration W (φ x) (φ y) ≤ 2 * a)
    (g : Compare V A x D C)
    (c : Caloric W B u (travelCylinder W t (φ x) (2 * a)))
    (n : ∀ q ∈ travelCylinder W t (φ x) (2 * a), 0 ≤ u q.1 q.2)
    (b : s ∈ Ioo (t - a ^ 2 / 4) (t - a ^ 2 / 16)) :
    u s (φ x) + a * (∑ i, |VectorForm.horizontal (W i) (u s) (φ x)|) ≤ C * u t (φ x) := by
  have q : 0 < a^2 := by positivity
  have r : (s-t)/a^2 ∈ Icc (-(1/4:ℝ)) (-(1/16:ℝ)) := by
    constructor
    · rw [le_div_iff₀ q]; linarith [b.1]
    rw [div_le_iff₀ q]; linarith [b.2]
  have e : ∀ z ∈ Icc (-1) 0 ×ˢ D, (a^2*z.1,φ z.2) ∈ travelCylinder W 0 (φ x) (2*a) := by
    intro z hz
    refine ⟨⟨?_,mul_nonpos_of_nonneg_of_nonpos q.le hz.1.2⟩,l _ hz.2⟩
    nlinarith [mul_le_mul_of_nonneg_left hz.1.1 q.le]
  have w := d.caloric (T:=Icc (-1) 0 ×ˢ D) j (fun _ hz => f hz.2) (c.translate 0) e
  have z := g _ w (fun z hz => n (a^2*z.1+(t-0),φ z.2) (by
    obtain ⟨⟨j₁,j₂⟩,k⟩ := e z hz
    exact ⟨⟨by linarith,by linarith⟩,k⟩)) _ r
  simp only [Function.comp_apply,mul_div_cancel₀ _ q.ne',mul_zero,zero_add,sub_zero,
    sub_add_cancel] at z
  have m : (s,φ x) ∈ travelCylinder W t (φ x) (2*a) :=
    ⟨⟨by nlinarith [b.1],by nlinarith [b.2]⟩,l _ h⟩
  have v := (c.joint m).space
  change CMDiffAt ∞ (u s) (φ x) at v
  simp only [fun i => d.first i (f h) v,abs_mul,abs_of_pos p,← Finset.mul_sum] at z
  exact z
end
end LiYau.Varying
