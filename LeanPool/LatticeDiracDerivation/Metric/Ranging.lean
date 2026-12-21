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
public import LeanPool.LatticeDiracDerivation.Metric.Regulation

/-! # Separation of the two ranging branches -/

@[expose] public section
namespace LeanMetric.Ranging
open Filter Topology Regulation
noncomputable section

/-- Positive spectral separation, with no use of the reference law. -/
theorem separation {x z f : ℝ} (hx : x ≤ 1) (hf : 1 < f)
    (root : shell x z f = 0) : 0 < 2 * f - 1 - x - z := by
  have h : f*(2*f-1-x-z) = f^2-x := by
    unfold shell at root
    linear_combination root
  exact pos_of_mul_pos_right (by rw [h]; nlinarith) (by linarith)

/-- Differentiate the actual exterior constraint P=A-W, with A held
fixed as χ changes along the path. -/
def exterior (A x : ℝ) := A - 3 * (x - 1) ^ 5

theorem derivative {A x g : ℝ} {f : ℝ → ℝ}
    (df : HasDerivAt f g x)
    (eq : ∀ᶠ y in 𝓝 x, shell y (exterior A y) (f y) = 0) :
    (2 * f x - 1 - x - exterior A x) * g = f x - 1 - 15 * (x - 1) ^ 4 * f x := by
  have dz : HasDerivAt (exterior A) (-(15*(x-1)^4)) x := by
    unfold exterior
    convert (((((hasDerivAt_id' x).sub_const 1).pow 5).const_mul 3).const_sub A) using 1
    ring
  have line := (((df.sub_const 1).mul (df.sub (hasDerivAt_id' x))).sub (dz.mul df))
  have h := line.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq eq)
  norm_num at h
  linarith

/-- Along a single exterior the squared spatial scale x/f is increasing,
regardless of the sign of the coordinate-speed change. -/
theorem distance_sign {x z f g s : ℝ} (hx : x ≤ 1) (px : 0 < x)
    (hf : 1 < f) (hs : 0 ≤ s) (root : shell x z f = 0)
    (dg : (2 * f - 1 - x - z) * g = f - 1 - s * f) : 0 < f - x * g := by
  have d := separation hx hf root
  have id : (2*f-1-x-z)*(f-x*g) = f*(f-x+x*s) := by
    unfold shell at root
    linear_combination root - x*dg
  apply pos_of_mul_pos_right _ d.le
  rw [id]
  exact mul_pos (by linarith) (by nlinarith)

theorem ruler_derivative {A x g : ℝ} {f : ℝ → ℝ}
    (hx : x ≤ 1) (px : 0 < x) (hf : 1 < f x)
    (df : HasDerivAt f g x)
    (eq : ∀ᶠ y in 𝓝 x, shell y (exterior A y) (f y) = 0) :
    ∃ b : ℝ, 0 < b ∧ HasDerivAt (fun y => y / f y) b x := by
  have h := distance_sign hx px hf (by positivity : 0 ≤ 15*(x-1)^4)
    eq.self_of_nhds (derivative df eq)
  refine ⟨(f x-x*g)/(f x)^2, div_pos h (sq_pos_of_pos (by linarith)), ?_⟩
  simpa using! (hasDerivAt_id' x).div df (by linarith : f x ≠ 0)

/-- At a prepared asymptotic state, the sign of the fixed-body
exterior slope depends on a polynomial in just the clock density. -/
def test (x : ℝ) := 13 - 23 * x + 15 * x * (15 * (x - 1) ^ 4)

theorem exterior_sign {x z f g : ℝ} (hx : x < 1) (px : 0 < x)
    (hf : 1 < f) (root : shell x z f = 0) (prep : prepared x z)
    (dg : (2 * f - 1 - x - z) * g = f - 1 - 15 * (x - 1) ^ 4 * f) :
    (g < 0 ↔ 0 < test x) ∧ (0 < g ↔ test x < 0) := by
  set s := 15*(x-1)^4 with ds
  have hs : 0 < s := by
    rw [ds]
    have hn : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne
    exact mul_pos (by norm_num) (by positivity)
  have d := separation hx.le hf root
  have u : 0 < f-x+x*s := by nlinarith
  have t : 0 < f*s/15 := div_pos (mul_pos (by linarith) hs) (by norm_num)
  have link : (2*f-1-x-z)*g*(f-x+x*s) = -(f*s/15)*test x := by
    have ew : (1-s)*z = s*(2/15)*(1+4*x) := by
      rw [ds]
      unfold prepared at prep
      linear_combination (2/3)*prep
    have id : (f-1-s*f)*(f-x+x*s) = -f*(s*(1-x+x*s)-z*(1-s)) := by
      unfold shell at root
      linear_combination (1-s)*root
    rw [dg,id,mul_comm z (1-s),ew]
    unfold test
    rw [← ds]
    ring
  have hh : g*((2*f-1-x-z)*(f-x+x*s)) = -(test x*(f*s/15)) := by
    linear_combination link
  have p := mul_pos d u
  constructor
  · rw [← neg_pos, ← mul_pos_iff_of_pos_right p, neg_mul,hh,neg_neg,
        mul_pos_iff_of_pos_right t]
  · rw [← mul_pos_iff_of_pos_right p, hh, ← neg_mul, mul_pos_iff_of_pos_right t,neg_pos]

theorem oppositeSigns :
    0 < test ((15.130466 : ℝ) ^ 2 / 361) ∧ test ((17 : ℝ) ^ 2 / 361) < 0 := by
  norm_num [test]

/-- The local clock is normalized by the ambient value. For a fractional
dent the speed slope η=x f'/f fixes the spatial slope η−1. -/
theorem metric {x g : ℝ} {f : ℝ → ℝ}
    (hf : 0 < f x) (df : HasDerivAt f g x) :
    HasDerivAt (fun d : ℝ => (1 - d) ^ 2 * f x / f (x * (1 - d) ^ 2))
      (2 * (x * g / f x - 1)) 0 := by
  have a : HasDerivAt (fun d : ℝ => (1-d)^2) (-2) 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2 using 1
    norm_num
  have b : HasDerivAt (fun d : ℝ => f (x*(1-d)^2)) (g*(x*(-2))) 0 := by
    have j : HasDerivAt f g (x*(1-(0:ℝ))^2) := by simpa using df
    exact j.comp 0 (a.const_mul x)
  convert (a.mul_const (f x)).div b (by simpa using hf.ne') using 1
  norm_num
  field_simp
  ring

end
end LeanMetric.Ranging
