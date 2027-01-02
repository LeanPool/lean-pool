/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import LeanPool.Gichev.Extension.SurfTransition

/-!
# The Piola identity in two dimensions
-/

@[expose] public section

/-!
The two-dimensional Piola identity in arbitrary smooth coordinates.
The derivatives of the adjugate cancel by equality of mixed partials.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real
open scoped ContDiff

namespace Coordinates

/-- First real coordinate of a planar change of variables. -/
def X (T : ℂ → ℂ) : Plane := Complex.reCLM ∘ T
/-- Second real coordinate of a planar change of variables. -/
def Y (T : ℂ → ℂ) : Plane := Complex.imCLM ∘ T
/-- Derivative of the first coordinate in the real direction. -/
def a (T : ℂ → ℂ) (z : ℂ) := first (X T) z 1
/-- Derivative of the first coordinate in the imaginary direction. -/
def b (T : ℂ → ℂ) (z : ℂ) := first (X T) z Complex.I
/-- Derivative of the second coordinate in the real direction. -/
def c (T : ℂ → ℂ) (z : ℂ) := first (Y T) z 1
/-- Derivative of the second coordinate in the imaginary direction. -/
def d (T : ℂ → ℂ) (z : ℂ) := first (Y T) z Complex.I
/-- Signed Jacobian determinant at the point `z`. -/
def J (T : ℂ → ℂ) (z : ℂ) := a T z * d T z - c T z * b T z

variable {T : ℂ → ℂ} {z : ℂ} {u v : Plane}

lemma X_smooth (h : ContDiffAt ℝ ∞ T z) : ContDiffAt ℝ 2 (X T) z :=
  (Complex.reCLM.contDiff.contDiffAt.comp z h).of_le (by simp)

lemma Y_smooth (h : ContDiffAt ℝ ∞ T z) : ContDiffAt ℝ 2 (Y T) z :=
  (Complex.imCLM.contDiff.contDiffAt.comp z h).of_le (by simp)

lemma X_first (h : DifferentiableAt ℝ T z) (x : ℂ) :
    first (X T) z x = (fderiv ℝ T z x).re := by
  rw [first, X, fderiv_comp _ Complex.reCLM.differentiableAt h, ContinuousLinearMap.fderiv]
  rfl

lemma Y_first (h : DifferentiableAt ℝ T z) (x : ℂ) :
    first (Y T) z x = (fderiv ℝ T z x).im := by
  rw [first, Y, fderiv_comp _ Complex.imCLM.differentiableAt h, ContinuousLinearMap.fderiv]
  rfl

lemma J_origin (s : SmoothMap T) : J T 0 = jac T := by
  rw [J, a, b, c, d, X_first s.diff, X_first s.diff, Y_first s.diff, Y_first s.diff]
  rfl

lemma diff_first (s : ContDiffAt ℝ 2 u z) (x : ℂ) :
    DifferentiableAt ℝ (fun y => first u y x) z :=
  ((s.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)).differentiableAt
    one_ne_zero).clm_apply (differentiableAt_const x)

lemma J_pos (s : SmoothMap T) (j : 0 < jac T) : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < J T z := by
  have H := Filter.Eventually.self_of_nhds s
  have f := X_smooth H
  have g := Y_smooth H
  have C : ContinuousAt (J T) 0 :=
    (((diff_first f 1).mul (diff_first g Complex.I)).sub
      ((diff_first g 1).mul (diff_first f Complex.I))).continuousAt
  exact C.eventually (eventually_gt_nhds (by rwa [J_origin s]))

lemma chain (h : DifferentiableAt ℝ T z) (f : DifferentiableAt ℝ u (T z)) (x : ℂ) :
    first (u ∘ T) z x = first (X T) z x * first u (T z) 1 +
      first (Y T) z x * first u (T z) Complex.I := by
  rw [X_first h, Y_first h]
  unfold first
  rw [fderiv_comp _ f h, ContinuousLinearMap.comp_apply]
  have e (w : ℂ) : w.re • (1 : ℂ) + w.im • Complex.I = w := by simp
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, e]

lemma chainX (h : DifferentiableAt ℝ T z) (f : DifferentiableAt ℝ u (T z)) :
    first (u ∘ T) z 1 = a T z * first u (T z) 1 + c T z * first u (T z) Complex.I :=
  chain h f 1

lemma chainY (h : DifferentiableAt ℝ T z) (f : DifferentiableAt ℝ u (T z)) :
    first (u ∘ T) z Complex.I = b T z * first u (T z) 1 + d T z * first u (T z) Complex.I :=
  chain h f Complex.I

/-- First coordinate of the composed flux multiplied by the adjugate Jacobian matrix. -/
def P (T : ℂ → ℂ) (u v : Plane) (z : ℂ) := d T z * u (T z) - b T z * v (T z)
/-- Second coordinate of the composed flux multiplied by the adjugate Jacobian matrix. -/
def Q (T : ℂ → ℂ) (u v : Plane) (z : ℂ) := a T z * v (T z) - c T z * u (T z)

lemma diff2 {p q r s : Plane} (hp : DifferentiableAt ℝ p z)
    (hq : DifferentiableAt ℝ q z) (hr : DifferentiableAt ℝ r z)
    (hs : DifferentiableAt ℝ s z) (x : ℂ) :
    first (fun t => p t * q t - r t * s t) z x =
      p z * first q z x + q z * first p z x -
      (r z * first s z x + s z * first r z x) := by
  unfold first
  rw [fderiv_fun_sub (hp.fun_mul hq) (hr.fun_mul hs), fderiv_fun_mul hp hq,
    fderiv_fun_mul hr hs]
  simp

lemma crossed (s : ContDiffAt ℝ 2 u z) :
    first (fun y => first u y Complex.I) z 1 = first (fun y => first u y 1) z Complex.I := by
  rw [MetricData.derivative_first s, MetricData.derivative_first s]
  exact s.isSymmSndFDerivAt (by simp) _ _

lemma piola (s : ContDiffAt ℝ ∞ T z)
    (du : DifferentiableAt ℝ u (T z)) (dv : DifferentiableAt ℝ v (T z)) :
    first (P T u v) z 1 + first (Q T u v) z Complex.I =
      J T z * (first u (T z) 1 + first v (T z) Complex.I) := by
  have h := s.differentiableAt (by simp)
  have f := X_smooth s
  have g := Y_smooth s
  have U := du.comp z h
  have V := dv.comp z h
  have da : DifferentiableAt ℝ (a T) z := diff_first f 1
  have db : DifferentiableAt ℝ (b T) z := diff_first f _
  have dc : DifferentiableAt ℝ (c T) z := diff_first g 1
  have dd : DifferentiableAt ℝ (d T) z := diff_first g _
  have xy : first (b T) z 1 = first (a T) z Complex.I := crossed f
  have yx : first (d T) z 1 = first (c T) z Complex.I := crossed g
  change first (fun t => d T t * (u ∘ T) t - b T t * (v ∘ T) t) z 1 +
    first (fun t => a T t * (v ∘ T) t - c T t * (u ∘ T) t) z Complex.I = _
  rw [diff2 dd U db V, diff2 da V dc U, xy, yx, chainX h du, chainX h dv,
    chainY h du, chainY h dv, J]
  ring

end Coordinates
end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
