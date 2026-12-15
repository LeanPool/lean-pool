/-
Copyright (c) 2026 Toru Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toru Tanaka, The-Anh Vu-Le
-/

/-
Modified from Toru Tanaka's MIT-licensed planar-opaque-set-bounds,
commit e8b63244eae652bdfc34d297c5c00a1f73c2118e.
The original copyright and permission notice follows.

MIT License

Copyright (c) 2026 Toru Tanaka

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module


public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Elementary Trigonometric, Radical, and Modulo-`π` Angle Bounds

Self-contained polynomial Taylor bounds for `Real.sin` and `Real.cos`, tight rational enclosures
for `√2` and `√3`, and distance-modulo-`π` angle inequalities used across the square, disk,
and equilateral-triangle opaque-set proofs.
-/


@[expose] public section

namespace PlanarOpaqueSets

/-! ## Monotonicity helper from nonnegative derivative -/

private lemma nonneg_of_deriv_nonneg_zero {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (h0 : f 0 = 0) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hd : ∀ t ∈ Set.Icc 0 x, 0 ≤ f' t) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
    · exact fun t _ => (hf t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf t).deriv]
      exact hd t (interior_subset ht)
  have := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  linarith

private lemma hasDerivAt_pow_div (n : ℕ) (c u : ℝ) :
    HasDerivAt (fun v : ℝ => v ^ n / c) ((n : ℝ) * u ^ (n - 1) / c) u :=
  (hasDerivAt_pow n u).div_const c

/-! ## Taylor bounds for `sin` and `cos` -/

lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (Real.sin_lt hpos).le

lemma cos_ge_one_sub_sq_div_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t by
    rcases le_total 0 x with hx | hx
    · exact this x hx
    · have h := this (-x) (by linarith)
      rw [Real.cos_neg] at h
      have hsq : (-x) ^ 2 = x ^ 2 := by ring
      linarith
  intro t ht
  have h := nonneg_of_deriv_nonneg_zero (f := fun u => Real.cos u - (1 - u ^ 2 / 2))
    (f' := fun u => u - Real.sin u) ht (by simp)
    (fun u =>
      ((Real.hasDerivAt_cos u).sub
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow_div 2 2 u))).congr_deriv
        (by norm_num; ring))
    (fun u hu => sub_nonneg.mpr (sin_le_self_of_nonneg hu.1))
  linarith

lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (Real.sin_gt_sub_cube hpos).le

lemma cos_le_poly4 (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact this x hx
    · have h := this (-x) (by linarith)
      rw [Real.cos_neg] at h
      have h2 : (-x) ^ 2 = x ^ 2 := by ring
      have h4 : (-x) ^ 4 = x ^ 4 := by ring
      linarith
  intro t ht
  have h := nonneg_of_deriv_nonneg_zero (f := fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
    (f' := fun u => Real.sin u - (u - u ^ 3 / 6)) ht (by simp)
    (fun u =>
      ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow_div 2 2 u)).add
        (hasDerivAt_pow_div 4 24 u)).sub (Real.hasDerivAt_cos u)).congr_deriv
        (by norm_num; ring))
    (fun u hu => sub_nonneg.mpr (sin_ge_sub_cube hu.1))
  linarith

lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_zero
    (f := fun u => u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u)
    (f' := fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u) hx (by simp)
    (fun u =>
      ((((hasDerivAt_id u).sub (hasDerivAt_pow_div 3 6 u)).add
        (hasDerivAt_pow_div 5 120 u)).sub (Real.hasDerivAt_sin u)).congr_deriv
        (by norm_num; ring))
    (fun u _ => sub_nonneg.mpr (cos_le_poly4 u))
  linarith

lemma cos_ge_poly6 (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t by
    rcases le_total 0 x with hx | hx
    · exact this x hx
    · have h := this (-x) (by linarith)
      rw [Real.cos_neg] at h
      have h2 : (-x) ^ 2 = x ^ 2 := by ring
      have h4 : (-x) ^ 4 = x ^ 4 := by ring
      have h6 : (-x) ^ 6 = x ^ 6 := by ring
      linarith
  intro t ht
  have h := nonneg_of_deriv_nonneg_zero
    (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
    (f' := fun u => u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u) ht (by simp)
    (fun u =>
      ((Real.hasDerivAt_cos u).sub
        ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow_div 2 2 u)).add
          (hasDerivAt_pow_div 4 24 u)).sub (hasDerivAt_pow_div 6 720 u))).congr_deriv
        (by norm_num; ring))
    (fun u hu => sub_nonneg.mpr (sin_le_poly5 hu.1))
  linarith

lemma sin_ge_poly7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_zero
    (f := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
    (f' := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) hx (by simp)
    (fun u =>
      ((Real.hasDerivAt_sin u).sub
        ((((hasDerivAt_id u).sub (hasDerivAt_pow_div 3 6 u)).add
          (hasDerivAt_pow_div 5 120 u)).sub (hasDerivAt_pow_div 7 5040 u))).congr_deriv
        (by norm_num; ring))
    (fun u _ => sub_nonneg.mpr (cos_ge_poly6 u))
  linarith

lemma cos_le_poly8 (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  suffices ∀ t : ℝ, 0 ≤ t →
      Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 by
    rcases le_total 0 x with hx | hx
    · exact this x hx
    · have h := this (-x) (by linarith)
      rw [Real.cos_neg] at h
      have h2 : (-x) ^ 2 = x ^ 2 := by ring
      have h4 : (-x) ^ 4 = x ^ 4 := by ring
      have h6 : (-x) ^ 6 = x ^ 6 := by ring
      have h8 : (-x) ^ 8 = x ^ 8 := by ring
      linarith
  intro t ht
  have h := nonneg_of_deriv_nonneg_zero
    (f := fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - Real.cos u)
    (f' := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) ht (by simp)
    (fun u =>
      ((((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow_div 2 2 u)).add
        (hasDerivAt_pow_div 4 24 u)).sub (hasDerivAt_pow_div 6 720 u)).add
          (hasDerivAt_pow_div 8 40320 u)).sub (Real.hasDerivAt_cos u)).congr_deriv
        (by norm_num; ring))
    (fun u hu => sub_nonneg.mpr (sin_ge_poly7 hu.1))
  linarith

/-! ## Tight rational enclosures for `√2` and `√3` -/

lemma sqrt_two_gt : (14142135 : ℝ) / 10 ^ 7 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt_two_lt : Real.sqrt 2 < (14142136 : ℝ) / 10 ^ 7 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma sqrt_three_gt : (17320508 : ℝ) / 10 ^ 7 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt_three_lt : Real.sqrt 3 < (17320509 : ℝ) / 10 ^ 7 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ## Angle distance modulo `π` -/

/-- Distance between two line directions `a, b` modulo `π`, taking values in `[0, π / 2]`. -/
noncomputable def angDistModPi (a b : ℝ) : ℝ :=
  Real.arccos |Real.cos (a - b)|

lemma angDistModPi_nonneg (a b : ℝ) : 0 ≤ angDistModPi a b :=
  Real.arccos_nonneg _

lemma angDistModPi_le_pi_div_two (a b : ℝ) : angDistModPi a b ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (abs_nonneg _)

lemma cos_angDistModPi (a b : ℝ) : Real.cos (angDistModPi a b) = |Real.cos (a - b)| :=
  Real.cos_arccos (by linarith [abs_nonneg (Real.cos (a - b))]) (Real.abs_cos_le_one _)

lemma sin_angDistModPi (a b : ℝ) : Real.sin (angDistModPi a b) = |Real.sin (a - b)| := by
  have h1 : Real.sin (angDistModPi a b) ^ 2 = Real.sin (a - b) ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq (angDistModPi a b)
    have hcs2 := Real.sin_sq_add_cos_sq (a - b)
    rw [cos_angDistModPi, sq_abs] at hcs
    linarith
  have hnn : 0 ≤ Real.sin (angDistModPi a b) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angDistModPi_nonneg a b)
      (by linarith [angDistModPi_le_pi_div_two a b, Real.pi_pos])
  nlinarith [sq_abs (Real.sin (a - b)), abs_nonneg (Real.sin (a - b))]

lemma angDistModPi_comm (a b : ℝ) : angDistModPi a b = angDistModPi b a := by
  unfold angDistModPi
  rw [← Real.cos_neg (a - b), neg_sub]

lemma angDistModPi_add_pi_left (a b : ℝ) : angDistModPi (a + Real.pi) b = angDistModPi a b := by
  have h : a + Real.pi - b = (a - b) + Real.pi := by ring
  simp [angDistModPi, h, Real.cos_add_pi]

lemma angDistModPi_self (a : ℝ) : angDistModPi a a = 0 := by
  simp [angDistModPi]

/-- Key projection-width lower bound for the Crossing Lemma:
if `θ` makes angle `d = angDistModPi θ θ₀` with direction `θ₀`, and `α` lies within `κ ∈ [0, π/2]`
of the perpendicular direction `θ₀ + π / 2`, then `|cos (α - θ)| ≥ sin (d - κ)`. -/
lemma abs_cos_ge_sin_angDistModPi_sub {θ θ₀ α κ : ℝ}
    (hα : |α - (θ₀ + Real.pi / 2)| ≤ κ) (hκ0 : 0 ≤ κ) (hκpi : κ ≤ Real.pi / 2) :
    Real.sin (angDistModPi θ θ₀ - κ) ≤ |Real.cos (α - θ)| := by
  set d := angDistModPi θ θ₀
  set δ := α - (θ₀ + Real.pi / 2)
  have hcos_eq : |Real.cos (α - θ)| = |Real.sin ((θ - θ₀) - δ)| := by
    have harg : α - θ = (δ - (θ - θ₀)) + Real.pi / 2 := by dsimp [δ]; ring
    rw [harg, Real.cos_add_pi_div_two, abs_neg]
    have hneg : δ - (θ - θ₀) = -((θ - θ₀) - δ) := by ring
    rw [hneg, Real.sin_neg, abs_neg]
  rw [hcos_eq, Real.sin_sub, Real.sin_sub]
  have htri : |Real.sin (θ - θ₀) * Real.cos δ| - |Real.cos (θ - θ₀) * Real.sin δ| ≤
      |Real.sin (θ - θ₀) * Real.cos δ - Real.cos (θ - θ₀) * Real.sin δ| :=
    abs_sub_abs_le_abs_sub _ _
  have hcosδ : Real.cos κ ≤ |Real.cos δ| := by
    have h1 : Real.cos κ ≤ Real.cos |δ| :=
      Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg δ, hα.trans (by linarith [Real.pi_pos])⟩
        ⟨hκ0, by linarith [Real.pi_pos]⟩ hα
    rw [Real.cos_abs] at h1
    have hnn : 0 ≤ Real.cos δ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hα).1], by linarith [(abs_le.mp hα).2]⟩
    rwa [abs_of_nonneg hnn]
  have hsinδ : |Real.sin δ| ≤ Real.sin κ := by
    have h1 : Real.sin |δ| ≤ Real.sin κ :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [abs_nonneg δ, Real.pi_pos], hα.trans hκpi⟩
        ⟨by linarith [Real.pi_pos], hκpi⟩ hα
    have habs : |Real.sin δ| = Real.sin |δ| := by
      rcases le_total 0 δ with hδ0 | hδ0
      · rw [abs_of_nonneg hδ0,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [(abs_le.mp hα).2]))]
      · have hsn : 0 ≤ Real.sin (-δ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(abs_le.mp hα).1])
        rw [Real.sin_neg] at hsn
        rw [abs_of_nonpos hδ0, Real.sin_neg, abs_of_nonpos (by linarith)]
    linarith
  have hterm1 : Real.sin d * Real.cos κ ≤ |Real.sin (θ - θ₀) * Real.cos δ| := by
    rw [abs_mul, ← sin_angDistModPi θ θ₀]
    exact mul_le_mul_of_nonneg_left hcosδ
      (Real.sin_nonneg_of_nonneg_of_le_pi (angDistModPi_nonneg θ θ₀)
        (by linarith [angDistModPi_le_pi_div_two θ θ₀, Real.pi_pos]))
  have hterm2 : |Real.cos (θ - θ₀) * Real.sin δ| ≤ Real.cos d * Real.sin κ := by
    rw [abs_mul, ← cos_angDistModPi θ θ₀]
    exact mul_le_mul_of_nonneg_left hsinδ
      (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [angDistModPi_nonneg θ θ₀, Real.pi_pos], angDistModPi_le_pi_div_two θ θ₀⟩)
  linarith

end PlanarOpaqueSets
