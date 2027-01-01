/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.FreeProjection

/-! # Smooth homogeneous vector fields with weights at most two are affine -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

variable {σ : κ → ℕ} {f : (κ → ℝ) → (κ → ℝ)}

theorem two_weights_ray (j : ∀ i, 0 < σ i) (l : ∀ i, σ i ≤ 2)
    (c : ContDiff ℝ ∞ f)
    (s : ∀ a : ℝ, ∀ p : 0 < a, ∀ x, anisotropic σ a p (f x) =
      a • f (anisotropic σ a p x))
    (x : Z) {a : ℝ} (p : 0 < a) :
    f (a • x) = f 0 + a • (f x - f 0) := by
  have t := triangular_of_scaling j c s
  ext i
  have g := j i
  have h := l i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  by_cases e : σ i = 1
  · have u (y : Z) : f y i = f 0 i := t i y 0 (fun k h => by have := j k; omega)
    rw [u (a • x),u x,sub_self,mul_zero,add_zero]
  have z : σ i = 2 := by omega
  have m (b : ℝ) (q : 0 < b) (y : Z) : f (b • y) i = b * f y i := by
    have r := congrFun (s b q y) i
    rw [anisotropic_apply,z,Pi.smul_apply,smul_eq_mul] at r
    rw [t i (b • y) (anisotropic σ b q y) (fun k hk => by
      have := j k
      simp [anisotropic_apply,show σ k = 1 by omega])]
    exact mul_left_cancel₀ q.ne' (by rw [← r]; ring)
  have w := m 2 (by norm_num) 0
  rw [smul_zero] at w
  rw [m a p x,show f 0 i = 0 by linarith]
  ring

theorem affine_of_ray (c : ContDiff ℝ ∞ f)
    (h : ∀ y : Z, ∀ a : ℝ, 0 < a → f (a • y) = f 0 + a • (f y - f 0)) (x y : Z) :
    f (x+y) = f x + fderiv ℝ f 0 y := by
  have e (v : Z) : fderiv ℝ f 0 v = f v - f 0 := by
    have q : HasDerivAt (fun a : ℝ => a • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have g := ((c.differentiable (by simp) ((0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 q)
    have k : HasDerivAt (fun a : ℝ => f 0 + a • (f v - f 0)) (f v - f 0) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (f v - f 0)).const_add (f 0)
    have u := k.hasDerivWithinAt (s:=Ici 0)
    have w := u.congr (f₁:=fun a => f (a • v)) (by
      intro a ha
      rcases eq_or_lt_of_le (show 0 ≤ a from ha) with rfl|b
      · simp
      exact h v a b) (by simp)
    have z := uniqueDiffWithinAt_Ici (0:ℝ)
    simpa using ((g.hasDerivWithinAt.derivWithin z).symm.trans (w.derivWithin z))
  have r := e (x+y)
  rw [map_add,e x] at r
  rw [← sub_add_cancel (f (x+y)) (f 0),← r]
  abel

end
end LiYau.VectorForm
