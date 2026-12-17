/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Interval
public import Mathlib.Data.Matrix.Mul

/-! # Reconstructing a symmetric tensor from a clock and directional rays -/

@[expose] public section
namespace LeanMetric.LocalTensor
noncomputable section

/-- Real four-by-four matrix representing a tensor in one time and three space coordinates. -/
abbrev Tensor := Matrix (Fin 4) (Fin 4) ℝ

/-- Coordinate 0 is time. The remaining indices label spatial directions. -/
def metric (x f : ℝ) : Tensor :=
  Matrix.diagonal (fun i => if i = 0 then -x else x / f)

/-- Diagonal tensor with reciprocal entries of the calibrated covariant tensor. -/
def dual (x f : ℝ) : Tensor :=
  Matrix.diagonal (fun i => if i = 0 then (-x)⁻¹ else (x / f)⁻¹)

/-- Quadratic form in coordinates for a symmetric tensor. -/
def form (g : Tensor) (t u v w : ℝ) :=
  g 0 0 * t ^ 2 + g 1 1 * u ^ 2 + g 2 2 * v ^ 2 + g 3 3 * w ^ 2 +
  2 * (g 0 1 * t * u + g 0 2 * t * v + g 0 3 * t * w +
    g 1 2 * u * v + g 1 3 * u * w + g 2 3 * v * w)

/-- Only the clock and the outer cone are prescribed. Even the mixed
time-space entries of a candidate symmetric matrix are initially free. -/
structure Fits (x f : ℝ) (g : Tensor) : Prop where
  symm : ∀ i j, g i j = g j i
  clock : g 0 0 = -x
  null : ∀ t u v w : ℝ, u ^ 2 + v ^ 2 + w ^ 2 = f * t ^ 2 → form g t u v w = 0

variable {x f : ℝ}

theorem evaluation {g : Tensor} (h : ∀ i j, g i j = g j i) (v : Fin 4 → ℝ) :
    dotProduct v (g.mulVec v) = form g (v 0) (v 1) (v 2) (v 3) := by
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,form,
    h 1 0,h 2 0,h 3 0,h 2 1,h 3 1,h 3 2]
  ring

theorem interval (x f t u v w : ℝ) :
    form (metric x f) t u v w = -x * t ^ 2 + (x / f) * (u ^ 2 + v ^ 2 + w ^ 2) := by
  norm_num [form,metric,Matrix.diagonal_apply]
  ring

theorem null_iff (hx : 0 < x) (hf : 0 < f) (t u v w : ℝ) :
    form (metric x f) t u v w = 0 ↔ u ^ 2 + v ^ 2 + w ^ 2 = f * t ^ 2 := by
  rw [interval,show -x*t^2 + x/f*(u^2+v^2+w^2) = x/f*(u^2+v^2+w^2-f*t^2) by
    field_simp; ring,mul_eq_zero]
  simp [hx.ne',hf.ne',sub_eq_zero]

theorem existsFit (hx : 0 < x) (hf : 0 < f) : Fits x f (metric x f) := by
  refine ⟨?_,by simp [metric],fun t u v w => (null_iff hx hf t u v w).mpr⟩
  intro i j
  by_cases h : i = j
  · rw [h]
  simp [metric,h,Ne.symm h]

theorem signature (hx : 0 < x) (hf : 0 < f) :
    metric x f 0 0 < 0 ∧ (∀ i, i ≠ 0 → 0 < metric x f i i) ∧
    metric x f * dual x f = 1 ∧ dual x f * metric x f = 1 := by
  have b := div_pos hx hf
  refine ⟨by simpa [metric] using hx,fun i hi => by simpa [metric,hi] using b,?_,?_⟩ <;>
    rw [metric,dual,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one] <;>
    congr 1 <;> funext i <;> by_cases h : i = 0 <;> simp [h,hx.ne',hf.ne']

private theorem axial {a b s : ℝ} (hs : 0 < s) (sq : s ^ 2 = f)
    (p : -x + a * s ^ 2 + 2 * b * s = 0) (m : -x + a * (-s) ^ 2 + 2 * b * (-s) = 0) :
    a = x / f ∧ b = 0 := by
  have k : b*s = 0 := by linarith
  have h : a*s^2 = x := by linarith
  rw [sq] at h
  exact ⟨(eq_div_iff (sq ▸ pow_pos hs 2 : 0 < f).ne').mpr h,(mul_eq_zero.mp k).resolve_right hs.ne'⟩

theorem unique (hf : 0 < f) {g : Tensor} (h : Fits x f g) : g = metric x f := by
  let s := Real.sqrt f
  have hs : 0 < s := Real.sqrt_pos.mpr hf
  have sq : s^2 = f := Real.sq_sqrt hf.le
  obtain ⟨a,p⟩ := axial (x:=x) (a:=g 1 1) (b:=g 0 1) hs sq
    (by simpa [form,h.clock,mul_assoc] using h.null 1 s 0 0 (by simp [sq]))
    (by simpa [form,h.clock,mul_assoc] using h.null 1 (-s) 0 0 (by simp [sq]))
  obtain ⟨b,q⟩ := axial (x:=x) (a:=g 2 2) (b:=g 0 2) hs sq
    (by simpa [form,h.clock,mul_assoc] using h.null 1 0 s 0 (by simp [sq]))
    (by simpa [form,h.clock,mul_assoc] using h.null 1 0 (-s) 0 (by simp [sq]))
  obtain ⟨c,r⟩ := axial (x:=x) (a:=g 3 3) (b:=g 0 3) hs sq
    (by simpa [form,h.clock,mul_assoc] using h.null 1 0 0 s (by simp [sq]))
    (by simpa [form,h.clock,mul_assoc] using h.null 1 0 0 (-s) (by simp [sq]))
  have u := h.null (Real.sqrt 2) s s 0 (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq]; ring)
  have v := h.null (Real.sqrt 2) s 0 s (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq]; ring)
  have w := h.null (Real.sqrt 2) 0 s s (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq]; ring)
  have k : x/f*f = x := div_mul_cancel₀ _ hf.ne'
  simp [form,h.clock,a,b,c,p,q,r,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq,k] at u v w
  have m : g 1 2 = 0 := by
    by_contra ne
    exact mul_ne_zero (mul_ne_zero ne hs.ne') hs.ne' (by linarith)
  have n : g 1 3 = 0 := by
    by_contra ne
    exact mul_ne_zero (mul_ne_zero ne hs.ne') hs.ne' (by linarith)
  have o : g 2 3 = 0 := by
    by_contra ne
    exact mul_ne_zero (mul_ne_zero ne hs.ne') hs.ne' (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [metric,Matrix.diagonal_apply,h.clock,a,b,c,p,q,r,m,n,o,
      h.symm 1 0,h.symm 2 0,h.symm 3 0,h.symm 2 1,h.symm 3 1,h.symm 3 2]

theorem vacuum (t u v w : ℝ) :
    form (metric 1 (Interval.fast 1 0)) t u v w = -t ^ 2 + (u ^ 2 + v ^ 2 + w ^ 2) := by
  rw [interval]
  norm_num [Interval.fast,Interval.disc]

end
end LeanMetric.LocalTensor
