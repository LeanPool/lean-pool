/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Three mirrors with a right angle on the sphere, in the plane and in the upper half-plane

For two real numbers `a`, `b` (which will be `cos (π / p)` and `cos (π / q)`), three mirrors with
unit normals `n₀, n₁, n₂` such that `⟨n₀, n₁⟩ = -a`, `⟨n₁, n₂⟩ = -b`, `⟨n₀, n₂⟩ = 0`, written down:

* on the unit sphere of `ℝ³` if `a² + b² < 1` (`Sphere.form`, `Sphere.mirror`);
* in the complex plane if `a² + b² = 1` (`Plane.form`, `Plane.mirror`): the real axis, the line
  `a y + b x = 1`, and the imaginary axis;
* in the upper half-plane if `1 < a² + b²` (`HalfPlane.form`, `HalfPlane.mirror`): the unit circle,
  a geodesic depending on `a` and `b`, and the imaginary axis.

In the three cases the reflections are isometries, the values of the three equations change under
them by the formula of `MirrorSystem` and determine the point, and a reflection brings a point on
the wrong side of its mirror nearer to every point on the right side.

In the upper half-plane the reflection in the geodesic `k |z|² - 2 m x - n = 0`, `m² + n k = 1`, is
the action of the matrix `(m, n; k, -m)`, of trace `0` and determinant `-1`. Tau Ceti describes the
same reflections by an element of `PSL(2, ℝ)` moving the imaginary axis to the geodesic; the
equation is used here because the relations between the three mirrors are read on it.
-/

@[expose] public section

namespace LeanPool.RegularTilings

open Real

/-! ### The upper half-plane -/

namespace HalfPlane

open UpperHalfPlane Matrix

/-- The matrix `(m, n; k, -m)`. -/
noncomputable def mat (m n k : ℝ) (h : m ^ 2 + n * k = 1) : GL (Fin 2) ℝ :=
  .mkOfDetNeZero !![m, n; k, -m] (by rw [det_fin_two_of]; intro h'; linarith)

/-- The equation `(k |z|² - 2 m x - n) / y` of the geodesic fixed by `(m, n; k, -m)`. -/
noncomputable def form (m n k : ℝ) (z : ℍ) : ℝ :=
  (k * (z.re ^ 2 + z.im ^ 2) - 2 * m * z.re - n) / z.im

variable {m n k : ℝ} (h : m ^ 2 + n * k = 1)

theorem normSq_denom (z : ℍ) :
    Complex.normSq (denom (mat m n k h) z) = 1 + k * z.im * form m n k z := by
  have hz := z.im_ne_zero
  have h1 : denom (mat m n k h) z = k * z - m := by simp [denom, mat, sub_eq_add_neg]
  rw [h1, form, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, coe_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, coe_im, add_zero]
  field_simp
  linear_combination h

theorem im_smul_mat (z : ℍ) :
    (mat m n k h • z).im = z.im / (1 + k * z.im * form m n k z) := by
  have hd : (mat m n k h).det.val = -1 := by
    simp [mat, det_fin_two_of]; linarith
  rw [im_smul_eq_div_normSq, normSq_denom, hd]
  simp

include h in
theorem one_add_pos (z : ℍ) : 0 < 1 + k * z.im * form m n k z := by
  rw [← normSq_denom h]
  exact normSq_denom_pos _ z.im_ne_zero

theorem re_smul_mat (z : ℍ) :
    (mat m n k h • z).re =
      (z.re + m * z.im * form m n k z) / (1 + k * z.im * form m n k z) := by
  have hz := z.im_ne_zero
  have h1 : denom (mat m n k h) z = k * z - m := by simp [denom, mat, sub_eq_add_neg]
  have h2 : num (mat m n k h) z = m * z + n := by simp [num, mat]
  have h3 := (one_add_pos h z).ne'
  rw [re_smul, Complex.div_re, normSq_denom, ← add_div, h1, h2]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, coe_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re, Complex.add_im, Complex.mul_im, coe_im, add_zero,
    Complex.sub_im, form]
  field_simp
  linear_combination z.re * h

theorem re_sq_add_im_sq_smul_mat (z : ℍ) :
    (mat m n k h • z).re ^ 2 + (mat m n k h • z).im ^ 2 =
      (z.re ^ 2 + z.im ^ 2 - n * z.im * form m n k z) / (1 + k * z.im * form m n k z) := by
  have hz := z.im_ne_zero
  have h3 := (one_add_pos h z).ne'
  rw [re_smul_mat, im_smul_mat, div_pow, div_pow, ← add_div, div_eq_div_iff (by positivity) h3]
  have hf : z.im * form m n k z = k * (z.re ^ 2 + z.im ^ 2) - 2 * m * z.re - n := by
    rw [form]; field_simp
  generalize form m n k z = f at *
  linear_combination (1 + k * z.im * f) * z.im * f * (z.im * f * h + hf)

/-- The values of the equations at the image of a point by a reflection. -/
theorem form_smul (m' n' k' : ℝ) (z : ℍ) :
    form m' n' k' (mat m n k h • z) =
      form m' n' k' z - (2 * m * m' + n * k' + k * n') * form m n k z := by
  have hz := z.im_ne_zero
  have h3 := (one_add_pos h z).ne'
  rw [form, re_sq_add_im_sq_smul_mat, re_smul_mat, im_smul_mat]
  generalize form m n k z = f at *
  rw [form]
  generalize hD : 1 + k * z.im * f = D at *
  field_simp
  linear_combination n' * hD

theorem cosh_dist_eq (z w : ℍ) : cosh (dist z w) =
    (z.re ^ 2 + z.im ^ 2 - 2 * z.re * w.re + (w.re ^ 2 + w.im ^ 2)) / (2 * z.im * w.im) := by
  have hz := z.im_ne_zero
  have hw := w.im_ne_zero
  rw [cosh_dist, Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, coe_re, Complex.sub_im, coe_im]
  field_simp
  ring

/-- The distance to a point and to its image by a reflection. -/
theorem cosh_dist_smul (z w : ℍ) : cosh (dist (mat m n k h • z) w) =
    cosh (dist z w) + form m n k z * form m n k w / 2 := by
  have hz := z.im_ne_zero
  have hw := w.im_ne_zero
  have h3 := (one_add_pos h z).ne'
  rw [cosh_dist_eq, cosh_dist_eq, re_sq_add_im_sq_smul_mat, re_smul_mat, im_smul_mat]
  rw [show form m n k w = (k * (w.re ^ 2 + w.im ^ 2) - 2 * m * w.re - n) / w.im from rfl]
  generalize form m n k z = f at *
  generalize hD : 1 + k * z.im * f = D at *
  field_simp
  linear_combination -(w.re ^ 2 + w.im ^ 2) * hD

theorem mat_mul_self : mat m n k h * mat m n k h = 1 := by
  refine Units.ext ?_
  change !![m, n; k, -m] * !![m, n; k, -m] = 1
  rw [mul_fin_two, one_fin_two, show m * m + n * k = 1 by linear_combination h,
    show m * n + n * -m = 0 by ring, show k * m + -m * k = 0 by ring,
    show k * n + -m * -m = 1 by linear_combination h]

theorem mat_smul_smul (z : ℍ) : mat m n k h • mat m n k h • z = z := by
  rw [smul_smul, mat_mul_self, one_smul]

theorem form_smul_self (z : ℍ) : form m n k (mat m n k h • z) = -form m n k z := by
  rw [form_smul]
  linear_combination (-2 * form m n k z) * h

/-- The reflection in the geodesic `k |z|² - 2 m x - n = 0`. -/
noncomputable def mirror : ℍ ≃ᵢ ℍ :=
  .mk' (mat m n k h • ·) (mat m n k h • ·) (mat_smul_smul h) (.of_dist_eq fun z w => by
    have h1 : cosh (dist (mat m n k h • z) (mat m n k h • w)) = cosh (dist z w) := by
      rw [cosh_dist_smul, dist_comm z, cosh_dist_smul, form_smul_self, dist_comm w]
      ring
    exact cosh_strictMonoOn.injOn dist_nonneg dist_nonneg h1)

theorem mirror_apply (z : ℍ) : mirror h z = mat m n k h • z := rfl

theorem continuous_form : Continuous (form m n k) := by
  unfold form
  exact (by fun_prop : Continuous fun z : ℍ => k * (z.re ^ 2 + z.im ^ 2) - 2 * m * z.re - n).div
    continuous_im im_ne_zero

include h in
/-- A geodesic of the half-plane has a point. -/
theorem exists_form_eq_zero : ∃ z, form m n k z = 0 := by
  by_cases hk : k = 0
  · subst hk
    have hm : m ≠ 0 := by rintro rfl; norm_num at h
    refine ⟨⟨⟨-n / (2 * m), 1⟩, one_pos⟩, ?_⟩
    change (0 * ((-n / (2 * m)) ^ 2 + 1 ^ 2) - 2 * m * (-n / (2 * m)) - n) / 1 = 0
    field_simp
    ring
  · refine ⟨⟨⟨m / k, 1 / |k|⟩, one_div_pos.2 (abs_pos.2 hk)⟩, ?_⟩
    change (k * ((m / k) ^ 2 + (1 / |k|) ^ 2) - 2 * m * (m / k) - n) / _ = 0
    rw [div_pow 1, sq_abs]
    refine div_eq_zero_iff.2 (Or.inl ?_)
    field_simp
    linear_combination -h

theorem dist_mirror_lt {z w : ℍ} (hz : form m n k z < 0) (hw : 0 < form m n k w) :
    dist (mirror h z) w < dist z w := by
  rw [← abs_of_nonneg (dist_nonneg (x := mirror h z)), ← abs_of_nonneg (dist_nonneg (x := z)),
    ← cosh_lt_cosh, mirror_apply, cosh_dist_smul]
  have := mul_neg_of_neg_of_pos hz hw
  linarith

/-- The triples `(m, n, k)` of the three mirrors, for `t = √(a² + b² - 1)`. -/
noncomputable def coef (a b t : ℝ) : Fin 3 → ℝ × ℝ × ℝ :=
  ![(0, 1, 1), (b, -a - t, -a + t), (-1, 0, 0)]

section Triangle

variable (a b t : ℝ)

/-- The equation of the `i`-th mirror. -/
noncomputable def eqn (i : Fin 3) (z : ℍ) : ℝ :=
  form (coef a b t i).1 (coef a b t i).2.1 (coef a b t i).2.2 z

theorem eqn_zero (z : ℍ) : eqn a b t 0 z = (z.re ^ 2 + z.im ^ 2 - 1) / z.im := by
  change (1 * (z.re ^ 2 + z.im ^ 2) - 2 * 0 * z.re - 1) / z.im = _
  ring

theorem eqn_one (z : ℍ) :
    eqn a b t 1 z = ((t - a) * (z.re ^ 2 + z.im ^ 2) - 2 * b * z.re + a + t) / z.im := by
  change ((-a + t) * (z.re ^ 2 + z.im ^ 2) - 2 * b * z.re - (-a - t)) / z.im = _
  ring

theorem eqn_two (z : ℍ) : eqn a b t 2 z = 2 * z.re / z.im := by
  change (0 * (z.re ^ 2 + z.im ^ 2) - 2 * -1 * z.re - 0) / z.im = _
  ring

variable {a b t}

/-- The three equations determine the point. -/
theorem eqn_ext (ht : 0 < t) {z w : ℍ} (h : ∀ i, eqn a b t i z = eqn a b t i w) : z = w := by
  have hz := z.im_pos
  have hw := w.im_pos
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [eqn_zero, eqn_zero, div_eq_div_iff hz.ne' hw.ne'] at h0
  rw [eqn_one, eqn_one, div_eq_div_iff hz.ne' hw.ne'] at h1
  rw [eqn_two, eqn_two, div_eq_div_iff hz.ne' hw.ne'] at h2
  have h3 : z.im = w.im := by
    have : 2 * t * (w.im - z.im) = 0 := by linear_combination h1 - (t - a) * h0 + b * h2
    rcases mul_eq_zero.1 this with h | h <;> linarith
  refine UpperHalfPlane.ext (Complex.ext ?_ h3)
  rw [h3] at h2
  have := mul_right_cancel₀ hw.ne' h2
  change z.re = w.re
  linarith

theorem eqn_ne_zero (ht : 0 < t) (z : ℍ) : ∃ i, eqn a b t i z ≠ 0 := by
  by_contra! h
  have hz := z.im_pos
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [eqn_zero, div_eq_zero_iff, or_iff_left hz.ne'] at h0
  rw [eqn_one, div_eq_zero_iff, or_iff_left hz.ne'] at h1
  rw [eqn_two, div_eq_zero_iff, or_iff_left hz.ne'] at h2
  have : 2 * t = 0 := by linear_combination h1 - (t - a) * h0 + b * h2
  linarith

/-- The point `i + t/2` is in the open chamber. -/
theorem eqn_interior (ha : a ≤ 1) (hb : b ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ z, ∀ i, 0 < eqn a b t i z := by
  refine ⟨⟨⟨t / 2, 1⟩, one_pos⟩, fun i => ?_⟩
  fin_cases i
  · refine (eqn_zero a b t _).symm ▸ div_pos ?_ one_pos
    change 0 < (t / 2) ^ 2 + 1 ^ 2 - 1
    nlinarith
  · refine (eqn_one a b t _).symm ▸ div_pos ?_ one_pos
    change 0 < (t - a) * ((t / 2) ^ 2 + 1 ^ 2) - 2 * b * (t / 2) + a + t
    have h1 : b * t ≤ 1 * t := by gcongr
    have h2 : a * t ^ 2 ≤ 1 * t ^ 2 := by gcongr
    have h3 : t * t ≤ t * 1 := by gcongr
    have h4 : 0 < t ^ 3 := by positivity
    nlinarith
  · refine (eqn_two a b t _).symm ▸ div_pos ?_ one_pos
    change 0 < 2 * (t / 2)
    linarith

/-- The vertex `i` with the angle `π/2`. -/
theorem vertex_zero_two (ht : 0 < t) :
    ∃ z, eqn a b t 0 z = 0 ∧ eqn a b t 2 z = 0 ∧ 0 < eqn a b t 1 z := by
  refine ⟨⟨⟨0, 1⟩, one_pos⟩, ?_, ?_, ?_⟩
  · rw [eqn_zero]
    change ((0 : ℝ) ^ 2 + 1 ^ 2 - 1) / 1 = 0
    norm_num
  · rw [eqn_two]
    change (2 * 0 : ℝ) / 1 = 0
    norm_num
  · rw [eqn_one]
    change 0 < ((t - a) * ((0 : ℝ) ^ 2 + 1 ^ 2) - 2 * b * 0 + a + t) / 1
    linarith

/-- The vertex with the angle of cosine `b`. -/
theorem vertex_one_two (ha : 0 ≤ a) (hb : b ^ 2 < 1) (ht : 0 < t) (h : t ^ 2 = a ^ 2 + b ^ 2 - 1) :
    ∃ z, eqn a b t 1 z = 0 ∧ eqn a b t 2 z = 0 ∧ 0 < eqn a b t 0 z := by
  have hat : t < a := lt_of_pow_lt_pow_left₀ 2 ha (by linarith)
  have hd : 0 < a - t := by linarith
  have hy : 0 < (a + t) / (a - t) := div_pos (by linarith) hd
  have hy2 := sq_sqrt hy.le
  refine ⟨⟨⟨0, √((a + t) / (a - t))⟩, sqrt_pos.2 hy⟩, ?_, ?_, ?_⟩
  · rw [eqn_one]
    change ((t - a) * ((0 : ℝ) ^ 2 + √((a + t) / (a - t)) ^ 2) - 2 * b * 0 + a + t) / _ = 0
    rw [hy2]
    refine div_eq_zero_iff.2 (Or.inl ?_)
    field_simp
    ring
  · rw [eqn_two]
    change (2 * 0 : ℝ) / _ = 0
    simp
  · rw [eqn_zero]
    refine div_pos ?_ (sqrt_pos.2 hy)
    change 0 < (0 : ℝ) ^ 2 + √((a + t) / (a - t)) ^ 2 - 1
    rw [hy2, zero_pow two_ne_zero, zero_add, sub_pos, one_lt_div hd]
    linarith

/-- The vertex with the angle of cosine `a`. -/
theorem vertex_zero_one (ha : a ^ 2 < 1) (hb : 0 ≤ b) (ht : 0 < t) (h : t ^ 2 = a ^ 2 + b ^ 2 - 1) :
    ∃ z, eqn a b t 0 z = 0 ∧ eqn a b t 1 z = 0 ∧ 0 < eqn a b t 2 z := by
  have hbt : t < b := lt_of_pow_lt_pow_left₀ 2 hb (by linarith)
  have hb0 : 0 < b := ht.trans hbt
  have hx1 : t / b < 1 := (div_lt_one hb0).2 hbt
  have hx0 : 0 < t / b := div_pos ht hb0
  have hy : 0 < 1 - (t / b) ^ 2 := by nlinarith
  have hy2 := sq_sqrt hy.le
  refine ⟨⟨⟨t / b, √(1 - (t / b) ^ 2)⟩, sqrt_pos.2 hy⟩, ?_, ?_, ?_⟩
  · rw [eqn_zero]
    change ((t / b) ^ 2 + √(1 - (t / b) ^ 2) ^ 2 - 1) / _ = 0
    rw [hy2]
    refine div_eq_zero_iff.2 (Or.inl (by ring))
  · rw [eqn_one]
    change ((t - a) * ((t / b) ^ 2 + √(1 - (t / b) ^ 2) ^ 2) - 2 * b * (t / b) + a + t) / _ = 0
    rw [hy2]
    refine div_eq_zero_iff.2 (Or.inl ?_)
    field_simp
    ring
  · rw [eqn_two]
    exact div_pos (mul_pos two_pos hx0) (sqrt_pos.2 hy)

/-- Two of the three geodesics have at most one common point. -/
theorem eqn_unique (ht : 0 < t) (z w : ℍ) :
    (eqn a b t 0 z = 0 → eqn a b t 2 z = 0 → eqn a b t 0 w = 0 → eqn a b t 2 w = 0 → z = w) ∧
    (eqn a b t 1 z = 0 → eqn a b t 2 z = 0 → eqn a b t 1 w = 0 → eqn a b t 2 w = 0 → z = w) ∧
    (eqn a b t 0 z = 0 → eqn a b t 1 z = 0 → eqn a b t 0 w = 0 → eqn a b t 1 w = 0 → z = w) := by
  have hz := z.im_pos
  have hw := w.im_pos
  have key : z.re = w.re → z.im ^ 2 = w.im ^ 2 → z = w := fun h1 h2 =>
    UpperHalfPlane.ext (Complex.ext h1 ((pow_left_inj₀ hz.le hw.le two_ne_zero).1 h2))
  simp only [eqn_zero, eqn_one, eqn_two, div_eq_zero_iff, hz.ne', hw.ne', or_false]
  refine ⟨fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 h4 => ?_⟩
  · have e1 : z.re = 0 := by linarith
    have e2 : w.re = 0 := by linarith
    rw [e1] at h1
    rw [e2] at h3
    exact key (e1.trans e2.symm) (by linarith)
  · have e1 : z.re = 0 := by linarith
    have e2 : w.re = 0 := by linarith
    rw [e1] at h1
    rw [e2] at h3
    refine key (e1.trans e2.symm) (mul_left_cancel₀ (a := t - a) (fun h => ?_) (by linarith))
    rw [h] at h1
    linarith
  · have e1 : b * z.re = t := by linear_combination (1 / 2) * (t - a) * h1 - (1 / 2) * h2
    have e2 : b * w.re = t := by linear_combination (1 / 2) * (t - a) * h3 - (1 / 2) * h4
    have hb : b ≠ 0 := by
      rintro rfl
      linarith
    have e3 : z.re = w.re := mul_left_cancel₀ hb (e1.trans e2.symm)
    rw [e3] at h1
    exact key e3 (by linarith)

end Triangle

end HalfPlane

/-! ### The Euclidean plane -/

namespace Plane

/-- The equation `u x + v y + c` of a line. -/
def form (u v c : ℝ) (z : ℂ) : ℝ := u * z.re + v * z.im + c

/-- The reflection in the line `u x + v y + c = 0`, `u² + v² = 1`. -/
noncomputable def refl (u v c : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re - 2 * form u v c z * u, z.im - 2 * form u v c z * v⟩

variable {u v c : ℝ} (h : u ^ 2 + v ^ 2 = 1)

theorem form_refl (u' v' c' : ℝ) (z : ℂ) :
    form u' v' c' (refl u v c z) = form u' v' c' z - 2 * (u * u' + v * v') * form u v c z := by
  simp only [form, refl]
  ring

theorem dist_sq (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

include h in
theorem dist_refl_sq (z w : ℂ) :
    dist (refl u v c z) w ^ 2 = dist z w ^ 2 + 4 * form u v c z * form u v c w := by
  rw [dist_sq, dist_sq]
  simp only [refl, form]
  linear_combination (4 * (u * z.re + v * z.im + c) ^ 2) * h

include h in
theorem refl_refl (z : ℂ) : refl u v c (refl u v c z) = z := by
  apply Complex.ext
  · simp only [refl, form]
    linear_combination (4 * u * (u * z.re + v * z.im + c)) * h
  · simp only [refl, form]
    linear_combination (4 * v * (u * z.re + v * z.im + c)) * h

/-- The reflection in the line `u x + v y + c = 0`, as an isometry. -/
noncomputable def mirror (c : ℝ) : ℂ ≃ᵢ ℂ :=
  .mk' (refl u v c) (refl u v c) (refl_refl h) (.of_dist_eq fun z w => by
    have h1 : dist (refl u v c z) (refl u v c w) ^ 2 = dist z w ^ 2 := by
      rw [dist_refl_sq h, dist_comm z, dist_refl_sq h, form_refl, dist_comm w]
      linear_combination (-8 * form u v c z * form u v c w) * h
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h1)

theorem mirror_apply (z : ℂ) : mirror h c z = refl u v c z := rfl

theorem continuous_form : Continuous (form u v c) := by
  unfold form
  fun_prop

theorem dist_mirror_lt {z w : ℂ} (hz : form u v c z < 0) (hw : 0 < form u v c w) :
    dist (mirror h c z) w < dist z w := by
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [mirror_apply, dist_refl_sq h]
  have := mul_neg_of_neg_of_pos hz hw
  linarith

/-- The triples `(u, v, c)` of the three mirrors. -/
def coef (a b : ℝ) : Fin 3 → ℝ × ℝ × ℝ := ![(0, 1, 0), (-b, -a, 1), (1, 0, 0)]

section Triangle

variable (a b : ℝ)

/-- The equation of the `i`-th mirror. -/
def eqn (i : Fin 3) (z : ℂ) : ℝ := form (coef a b i).1 (coef a b i).2.1 (coef a b i).2.2 z

theorem eqn_zero (z : ℂ) : eqn a b 0 z = z.im := by
  change 0 * z.re + 1 * z.im + 0 = _
  ring

theorem eqn_one (z : ℂ) : eqn a b 1 z = 1 - b * z.re - a * z.im := by
  change -b * z.re + -a * z.im + 1 = _
  ring

theorem eqn_two (z : ℂ) : eqn a b 2 z = z.re := by
  change 1 * z.re + 0 * z.im + 0 = _
  ring

variable {a b}

theorem eqn_ext {z w : ℂ} (h : ∀ i, eqn a b i z = eqn a b i w) : z = w := by
  have h0 := h 0
  have h2 := h 2
  rw [eqn_zero, eqn_zero] at h0
  rw [eqn_two, eqn_two] at h2
  exact Complex.ext h2 h0

theorem eqn_ne_zero (z : ℂ) : ∃ i, eqn a b i z ≠ 0 := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [eqn_zero] at h0
  rw [eqn_two] at h2
  rw [eqn_one, h0, h2] at h1
  norm_num at h1

theorem eqn_interior (ha : a ≤ 1) (hb : b ≤ 1) : ∃ z, ∀ i, 0 < eqn a b i z := by
  refine ⟨⟨1 / 3, 1 / 3⟩, fun i => ?_⟩
  fin_cases i
  · refine (eqn_zero a b _).symm ▸ ?_
    norm_num
  · refine (eqn_one a b _).symm ▸ ?_
    change 0 < 1 - b * (1 / 3) - a * (1 / 3)
    linarith
  · refine (eqn_two a b _).symm ▸ ?_
    norm_num

theorem vertex_zero_two : ∃ z, eqn a b 0 z = 0 ∧ eqn a b 2 z = 0 ∧ 0 < eqn a b 1 z :=
  ⟨0, by simp [eqn_zero], by simp [eqn_two], by simp [eqn_one]⟩

theorem vertex_one_two (ha : 0 < a) :
    ∃ z, eqn a b 1 z = 0 ∧ eqn a b 2 z = 0 ∧ 0 < eqn a b 0 z := by
  refine ⟨⟨0, 1 / a⟩, ?_, eqn_two a b _, (eqn_zero a b _).symm ▸ one_div_pos.2 ha⟩
  rw [eqn_one]
  change 1 - b * 0 - a * (1 / a) = 0
  field_simp
  ring

theorem vertex_zero_one (hb : 0 < b) :
    ∃ z, eqn a b 0 z = 0 ∧ eqn a b 1 z = 0 ∧ 0 < eqn a b 2 z := by
  refine ⟨⟨1 / b, 0⟩, eqn_zero a b _, ?_, (eqn_two a b _).symm ▸ one_div_pos.2 hb⟩
  rw [eqn_one]
  change 1 - b * (1 / b) - a * 0 = 0
  field_simp
  ring

/-- Two of the three lines have at most one common point. -/
theorem eqn_unique (z w : ℂ) :
    (eqn a b 0 z = 0 → eqn a b 2 z = 0 → eqn a b 0 w = 0 → eqn a b 2 w = 0 → z = w) ∧
    (eqn a b 1 z = 0 → eqn a b 2 z = 0 → eqn a b 1 w = 0 → eqn a b 2 w = 0 → z = w) ∧
    (eqn a b 0 z = 0 → eqn a b 1 z = 0 → eqn a b 0 w = 0 → eqn a b 1 w = 0 → z = w) := by
  simp only [eqn_zero, eqn_one, eqn_two]
  refine ⟨fun h1 h2 h3 h4 => Complex.ext (h2.trans h4.symm) (h1.trans h3.symm),
    fun h1 h2 h3 h4 => Complex.ext (h2.trans h4.symm) ?_,
    fun h1 h2 h3 h4 => Complex.ext ?_ (h1.trans h3.symm)⟩
  · rw [h2] at h1
    rw [h4] at h3
    refine mul_left_cancel₀ (a := a) (fun h => ?_) (by linarith)
    rw [h] at h1
    norm_num at h1
  · rw [h1] at h2
    rw [h3] at h4
    refine mul_left_cancel₀ (a := b) (fun h => ?_) (by linarith)
    rw [h] at h2
    norm_num at h2

end Triangle

end Plane

/-! ### The sphere -/

namespace Sphere

/-- The unit sphere of `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The equation `⟨n, x⟩` of a plane through the origin. -/
noncomputable def form (n : EuclideanSpace ℝ (Fin 3)) (x : S2) : ℝ := inner ℝ n x.val

variable {n : EuclideanSpace ℝ (Fin 3)} (h : inner ℝ n n = (1 : ℝ))

theorem inner_self (x : S2) : inner ℝ x.val x.val = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

/-- The reflection of the sphere in the plane orthogonal to `n`, `⟨n, n⟩ = 1`. -/
noncomputable def refl (x : S2) : S2 :=
  ⟨x.val - (2 * form n x) • n, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, inner_self,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, h,
      real_inner_comm n, form]
    ring⟩

theorem form_refl (n' : EuclideanSpace ℝ (Fin 3)) (x : S2) :
    form n' (refl h x) = form n' x - 2 * inner ℝ n n' * form n x := by
  rw [form, refl, inner_sub_right, real_inner_smul_right, ← form, real_inner_comm n']
  ring

theorem dist_sq (x y : S2) : dist x y ^ 2 = 2 - 2 * inner ℝ x.val y.val := by
  rw [Subtype.dist_eq, dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_self, inner_self, real_inner_comm x.val]
  ring

theorem dist_refl_sq (x y : S2) :
    dist (refl h x) y ^ 2 = dist x y ^ 2 + 4 * form n x * form n y := by
  rw [dist_sq, dist_sq, refl, inner_sub_left, real_inner_smul_left, form, form]
  ring

theorem form_refl_self (x : S2) : form n (refl h x) = -form n x := by
  rw [form_refl, h]; ring

theorem refl_refl (x : S2) : refl h (refl h x) = x := by
  apply Subtype.ext
  change x.val - (2 * form n x) • n - (2 * form n (refl h x)) • n = x.val
  rw [form_refl_self]
  module

/-- The reflection of the sphere in the plane orthogonal to `n`, as an isometry. -/
noncomputable def mirror : S2 ≃ᵢ S2 :=
  .mk' (refl h) (refl h) (refl_refl h) (.of_dist_eq fun x y => by
    have h1 : dist (refl h x) (refl h y) ^ 2 = dist x y ^ 2 := by
      rw [dist_refl_sq h, dist_comm x, dist_refl_sq h, form_refl_self, dist_comm y]
      ring
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h1)

theorem mirror_apply (x : S2) : mirror h x = refl h x := rfl

theorem continuous_form : Continuous (form n) := by
  unfold form
  fun_prop

theorem dist_mirror_lt {x y : S2} (hx : form n x < 0) (hy : 0 < form n y) :
    dist (mirror h x) y < dist x y := by
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [mirror_apply, dist_refl_sq h]
  have := mul_neg_of_neg_of_pos hx hy
  linarith

/-- The normals of the three mirrors, for `t = √(1 - a² - b²)`. -/
noncomputable def coef (a b t : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 1, 0], !₂[-b, -a, t], !₂[1, 0, 0]]

section Triangle

variable (a b t : ℝ)

/-- The equation of the `i`-th mirror. -/
noncomputable def eqn (i : Fin 3) (x : S2) : ℝ := form (coef a b t i) x

theorem eqn_zero (x : S2) : eqn a b t 0 x = x.val 1 := by
  simp [eqn, form, coef, PiLp.inner_apply, Fin.sum_univ_three]

theorem eqn_one (x : S2) : eqn a b t 1 x = t * x.val 2 - b * x.val 0 - a * x.val 1 := by
  simp only [eqn, form, coef, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  ring

theorem eqn_two (x : S2) : eqn a b t 2 x = x.val 0 := by
  simp [eqn, form, coef, PiLp.inner_apply, Fin.sum_univ_three]

variable {a b t}

theorem eqn_ext (ht : 0 < t) {x y : S2} (h : ∀ i, eqn a b t i x = eqn a b t i y) : x = y := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [eqn_zero, eqn_zero] at h0
  rw [eqn_two, eqn_two] at h2
  rw [eqn_one, eqn_one, h0, h2] at h1
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h2
  · exact h0
  · exact mul_left_cancel₀ ht.ne' (by linarith : t * x.val 2 = t * y.val 2)

theorem sum_sq (x : S2) : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
  have h := inner_self x
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h
  linarith

theorem eqn_ne_zero (ht : 0 < t) (x : S2) : ∃ i, eqn a b t i x ≠ 0 := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [eqn_zero] at h0
  rw [eqn_two] at h2
  rw [eqn_one, h0, h2, mul_zero, mul_zero, sub_zero, sub_zero, mul_eq_zero,
    or_iff_right ht.ne'] at h1
  have := sum_sq x
  rw [h0, h1, h2] at this
  norm_num at this

/-- The point of the sphere on the half-line of a vector which is not zero. -/
theorem exists_pos_mul {x y z : ℝ} (h : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ p : S2, p.val 0 = c * x ∧ p.val 1 = c * y ∧ p.val 2 = c * z := by
  have hs := sqrt_pos.2 h
  refine ⟨(√(x ^ 2 + y ^ 2 + z ^ 2))⁻¹, inv_pos.2 hs,
    ⟨(√(x ^ 2 + y ^ 2 + z ^ 2))⁻¹ • !₂[x, y, z], ?_⟩, rfl, rfl, rfl⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [norm_eq_abs, sq_abs, abs_inv, abs_of_pos hs]
  exact inv_mul_cancel₀ hs.ne'

theorem eqn_interior (ht : 0 < t) : ∃ x, ∀ i, 0 < eqn a b t i x := by
  obtain ⟨c, hc, x, h0, h1, h2⟩ := exists_pos_mul (x := t) (y := t) (z := b + a + 1) (by positivity)
  refine ⟨x, fun i => ?_⟩
  fin_cases i
  · refine (eqn_zero a b t x).symm ▸ ?_
    rw [h1]; positivity
  · refine (eqn_one a b t x).symm ▸ ?_
    rw [h0, h1, h2]
    have : 0 < c * t := by positivity
    linarith
  · refine (eqn_two a b t x).symm ▸ ?_
    rw [h0]; positivity

theorem vertex_zero_two (ht : 0 < t) :
    ∃ x, eqn a b t 0 x = 0 ∧ eqn a b t 2 x = 0 ∧ 0 < eqn a b t 1 x := by
  obtain ⟨c, hc, x, h0, h1, h2⟩ := exists_pos_mul (x := 0) (y := 0) (z := 1) (by norm_num)
  refine ⟨x, by rw [eqn_zero, h1, mul_zero], by rw [eqn_two, h0, mul_zero], ?_⟩
  rw [eqn_one, h0, h1, h2]
  have : 0 < c * t := by positivity
  linarith

theorem vertex_one_two (ht : 0 < t) :
    ∃ x, eqn a b t 1 x = 0 ∧ eqn a b t 2 x = 0 ∧ 0 < eqn a b t 0 x := by
  obtain ⟨c, hc, x, h0, h1, h2⟩ := exists_pos_mul (x := 0) (y := t) (z := a) (by positivity)
  refine ⟨x, ?_, by rw [eqn_two, h0, mul_zero], by rw [eqn_zero, h1]; positivity⟩
  rw [eqn_one, h0, h1, h2]
  ring

theorem vertex_zero_one (ht : 0 < t) :
    ∃ x, eqn a b t 0 x = 0 ∧ eqn a b t 1 x = 0 ∧ 0 < eqn a b t 2 x := by
  obtain ⟨c, hc, x, h0, h1, h2⟩ := exists_pos_mul (x := t) (y := 0) (z := b) (by positivity)
  refine ⟨x, by rw [eqn_zero, h1, mul_zero], ?_, by rw [eqn_two, h0]; positivity⟩
  rw [eqn_one, h0, h1, h2]
  ring

/-- Two of the three great circles have at most one common point on the right side of the third. -/
theorem eqn_unique (ht : 0 < t) {x y : S2} (hx : ∀ i, 0 ≤ eqn a b t i x)
    (hy : ∀ i, 0 ≤ eqn a b t i y) :
    (eqn a b t 0 x = 0 → eqn a b t 2 x = 0 → eqn a b t 0 y = 0 → eqn a b t 2 y = 0 → x = y) ∧
    (eqn a b t 1 x = 0 → eqn a b t 2 x = 0 → eqn a b t 1 y = 0 → eqn a b t 2 y = 0 → x = y) ∧
    (eqn a b t 0 x = 0 → eqn a b t 1 x = 0 → eqn a b t 0 y = 0 → eqn a b t 1 y = 0 → x = y) := by
  have sx := sum_sq x
  have sy := sum_sq y
  have key : ∀ i j k : Fin 3, (∀ l, l = i ∨ l = j ∨ l = k) → eqn a b t i x = eqn a b t i y →
      eqn a b t j x = eqn a b t j y → eqn a b t k x ^ 2 = eqn a b t k y ^ 2 → x = y :=
    fun i j k hl hi hj hk => eqn_ext (a := a) (b := b) ht fun l => by
      rcases hl l with rfl | rfl | rfl
      exacts [hi, hj, (pow_left_inj₀ (hx _) (hy _) two_ne_zero).1 hk]
  refine ⟨fun h1 h2 h3 h4 => key 0 2 1 (by decide) (h1.trans h3.symm) (h2.trans h4.symm) ?_,
    fun h1 h2 h3 h4 => key 1 2 0 (by decide) (h1.trans h3.symm) (h2.trans h4.symm) ?_,
    fun h1 h2 h3 h4 => key 0 1 2 (by decide) (h1.trans h3.symm) (h2.trans h4.symm) ?_⟩
  all_goals simp only [eqn_zero, eqn_one, eqn_two] at h1 h2 h3 h4 ⊢
  · rw [h1, h2] at sx ⊢
    rw [h3, h4] at sy ⊢
    linear_combination t ^ 2 * (sx - sy)
  · rw [h2] at sx h1
    rw [h4] at sy h3
    refine mul_left_cancel₀ (a := t ^ 2 + a ^ 2) (by positivity) ?_
    linear_combination t ^ 2 * (sx - sy) - (t * x.val 2 + a * x.val 1) * h1 +
      (t * y.val 2 + a * y.val 1) * h3
  · rw [h1] at sx h2
    rw [h3] at sy h4
    refine mul_left_cancel₀ (a := t ^ 2 + b ^ 2) (by positivity) ?_
    linear_combination t ^ 2 * (sx - sy) - (t * x.val 2 + b * x.val 0) * h2 +
      (t * y.val 2 + b * y.val 0) * h4

end Triangle

end Sphere

end LeanPool.RegularTilings
