/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Bootstrap
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Offsets
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Scale-normalized cost comparisons for one step of the center displacement recursion. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A linear lower test with lag at most `2l` controls the transverse displacement
in `W_l` units, with the cost still in physical units. -/
theorem center_linear_compare (μ : PtNorm 1) (t : ℝ) {c d l : ℝ} (hc : 0 ≤ c)
    (hd : 0 < d) (hl : 0 < l) (hdl : d ≤ 2 * l) (w : ℝ) :
    (c / 2) * (|w| / scaleW μ l t) * scaleR μ l t ≤ c * |w| / scaleR μ d t := by
  let Q := scaleR μ l t
  have hQ : 0 < Q := (Provider.scaleR_spec μ hl t).1
  have hQd := (Provider.scaleR_spec μ hd t).1
  have h₂ : scaleR μ (2 * l) t ≤ 2 * Q := by
    have hh := scaleR_le_sqrt_mul μ hl (show l ≤ 2 * l by linarith) t
    rw [mul_div_cancel_right₀ _ hl.ne'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) hQ.le)
  have hqd := (scaleR_mono μ hd hdl t).trans h₂
  have he : (c / 2) * (|w| / scaleW μ l t) * Q = (c * |w|) / (2 * Q) := by
    change (c / 2) * (|w| / Q ^ 2) * Q = _
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_left (mul_nonneg hc (abs_nonneg w)) hQd hqd

/-- The linear comparison first certifies the small slopes. The two shape lower bounds,
the upper bound, and l:iterate then give the logarithmic recursion. -/
theorem center_displacement_step_budget (μ : PtNorm 1)
    {c A B K p q u e C ρ : ℝ} (hc : 0 < c) (hA : 0 < A) (hB : 0 ≤ B)
    (hK : 0 < K) (hp : 1 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e) (he' : e ≤ 1) (hC : 0 < C) :
    ∃ D H : ℝ, 0 < D ∧ 0 < H ∧
      ∀ t l a w₁ w₂ A₁ A₂ : ℝ, 0 < l → 1 ≤ scaleR μ l t → 1 ≤ a →
      let X := |w₁| / scaleW μ l t
      let Y := |w₁ + w₂| / scaleW μ (2 * l) t
      let f := a * (1 + Real.log (2 + X + Y)) ^ q
      let Err := A * f * scaleR μ l t
      c * X * scaleR μ l t - Err ≤ A₁ → -Err ≤ A₂ →
      0 ≤ profileK μ t (2 * l) (w₁ + w₂) →
      profileK μ t (2 * l) (w₁ + w₂) ≤ K * (1 + Y) ^ p * scaleR μ (2 * l) t →
      A₁ + A₂ ≤ (1 + e) * profileK μ t (2 * l) (w₁ + w₂) + Err + B * scaleR μ l t →
      D * ((1 + Y) ^ p + a ^ 2) * scaleU μ l t ≤ u →
      (|w₁| ≤ u * l → |w₂| ≤ u * l →
        (1 - 3 * e) * profileK μ t l w₁ - (2 * Err + 2 * μ.val (pt2 0 1)) ≤ A₁ ∧
        (1 - 3 * e) * profileK μ t l w₂ - Err ≤ A₂) →
      (∀ E₁ E₂ E₃ b : ℝ, 0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ b →
        |w₁| ≤ u * l → |w₂| ≤ u * l →
        (1 - 3 * e) * profileK μ t l w₁ - E₁ ≤ A₁ →
        (1 - 3 * e) * profileK μ t l w₂ - E₂ ≤ A₂ →
        A₁ + A₂ ≤ (1 + 3 * e) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
        X ≤ ρ * Y + C * (1 + (b + E₁ + E₂ + E₃) / scaleR μ l t)) →
      X ≤ ρ * Y + H * f := by
  obtain ⟨D, hD, hBoot⟩ := center_bootstrap_linear hc
    (show 0 ≤ 4 * K by positivity) (show 0 ≤ A + B by positivity) hp hq
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  let H := C * (1 + B + 4 * A + 2 * V)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨D, H, hD, hH, ?_⟩
  intro t l a w₁ w₂ A₁ A₂ hl hQ₁ ha
  dsimp only
  intro hlin₁ hlin₂ hKnon hKbound hupp hsmall hshape hiter
  let Q := scaleR μ l t
  let W := scaleW μ l t
  let W₂ := scaleW μ (2 * l) t
  let X := |w₁| / W
  let Y := |w₁ + w₂| / W₂
  let f := a * (1 + Real.log (2 + X + Y)) ^ q
  let Err := A * f * Q
  have hQ := zero_lt_one.trans_le hQ₁
  have hW := scaleW_pos μ hl t
  have h2l : l ≤ 2 * l := by linarith
  have hW₂ := scaleW_pos μ (hl.trans_le h2l) t
  have hX : 0 ≤ X := div_nonneg (abs_nonneg _) hW.le
  have hY : 0 ≤ Y := div_nonneg (abs_nonneg _) hW₂.le
  have hf : 1 ≤ f := one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow
    (by linarith only [Real.log_nonneg (show 1 ≤ 2 + X + Y by linarith)]) hq)
  have hErr : 0 ≤ Err := by dsimp [Err]; positivity
  have hKbound' : (1 + e) * profileK μ t (2 * l) (w₁ + w₂) ≤ 4 * K * (1 + Y) ^ p * Q := by
    have hQ₂ := scaleR_le_sqrt_mul μ hl h2l t
    rw [mul_div_cancel_right₀ _ hl.ne'] at hQ₂
    have hQ₂' := hQ₂.trans (mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) hQ.le)
    calc
      _ ≤ 2 * (K * (1 + Y) ^ p * (2 * Q)) :=
        mul_le_mul (by linarith only [he']) (hKbound.trans
          (mul_le_mul_of_nonneg_left hQ₂' (by positivity))) hKnon (by positivity)
      _ = _ := by ring
  have hBudget : A₁ / Q + A₂ / Q ≤ 4 * K * (1 + Y) ^ p + (A + B) * f := by
    rw [← add_div, div_le_iff₀ hQ]
    change A₁ + A₂ ≤ _
    change A₁ + A₂ ≤ (1 + e) * profileK μ t (2 * l) (w₁ + w₂) + Err + B * Q at hupp
    dsimp only [Err] at hupp
    linarith only [hupp, hKbound', mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hf) hQ.le]
  have hLower₁ : c * X - (A + B) * f ≤ A₁ / Q := by
    rw [le_div_iff₀ hQ]
    change c * X * Q - Err ≤ A₁ at hlin₁
    dsimp only [Err] at hlin₁
    nlinarith only [hlin₁, mul_nonneg hB (mul_nonneg (zero_le_one.trans hf) hQ.le)]
  have hLower₂ : -((A + B) * f) ≤ A₂ / Q := by
    rw [le_div_iff₀ hQ]
    change -Err ≤ A₂ at hlin₂
    dsimp only [Err] at hlin₂
    nlinarith only [hlin₂, mul_nonneg hB (mul_nonneg (zero_le_one.trans hf) hQ.le)]
  have hMid := hBoot a X Y (A₁ / Q) (A₂ / Q) ha hX hY
    (by simpa only [f, mul_assoc] using hLower₁)
    (by simpa only [f, mul_assoc] using hLower₂) (by simpa only [f, mul_assoc] using hBudget)
  have hAbs₁ : |w₁| = X * W := (div_mul_cancel₀ _ hW.ne').symm
  have hAbs₂ : |w₂| ≤ (X + 2 * Y) * W := by
    have hh := (abs_sub ((w₁ + w₂)) w₁)
    rw [add_sub_cancel_left, hAbs₁, show |w₁ + w₂| = Y * W₂ from (div_mul_cancel₀ _ hW₂.ne').symm]
    at hh
    have hWcomp := (center_scaleW_compare μ t hl h2l).2
    rw [mul_div_cancel_right₀ _ hl.ne'] at hWcomp
    linarith only [hh, mul_le_mul_of_nonneg_left hWcomp hY]
  have hMid' : (X + 2 * Y) * W ≤ u * l := by
    refine (mul_le_mul_of_nonneg_right hMid hW.le).trans ?_
    have hs := mul_le_mul_of_nonneg_right hsmall hl.le
    change D * ((1 + Y) ^ p + a ^ 2) * (W / l) * l ≤ _ at hs
    rwa [mul_assoc, div_mul_cancel₀ _ hl.ne'] at hs
  have hSlope₁ : |w₁| ≤ u * l := (hAbs₁.le.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hY] : X ≤ X + 2 * Y) hW.le)).trans hMid'
  have hSlope₂ := hAbs₂.trans hMid'
  obtain ⟨hs₁, hs₂⟩ := hshape hSlope₁ hSlope₂
  have hUpper' := hupp.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith only [he] : 1 + e ≤ 1 + 3 * e) hKnon) le_rfl) le_rfl)
  have hRec := hiter (2 * Err + 2 * V) Err Err (B * Q)
    (by positivity) hErr hErr (by positivity) hSlope₁ hSlope₂ hs₁ hs₂ hUpper'
  have hnorm : 1 + (B * Q + (2 * Err + 2 * V) + Err + Err) / Q ≤ (1 + B + 4 * A + 2 * V) * f := by
    have hbase : 2 * V ≤ (2 * V * f) * Q := by
      exact (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * V) hf).trans
        (le_mul_of_one_le_right (by positivity) hQ₁)
    apply le_of_mul_le_mul_right _ hQ
    rw [add_mul, div_mul_cancel₀ _ hQ.ne']
    dsimp only [Err]
    nlinarith only [hbase, mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (show 0 ≤ 1 + B by
    positivity) hf) hQ.le]
  change X ≤ ρ * Y + H * f
  exact hRec.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hnorm hC.le).trans_eq (by
    dsimp [H]; ring)))


/-- A bound for the parent's displacement controls the smaller window's slope parameter. -/
theorem center_small_step_budget {D p x g₀ g₁ T U V u : ℝ} (hD : 0 ≤ D) (hp : 1 ≤ p)
    (hx : 0 ≤ x) (hg₀ : 0 ≤ g₀) (hg : g₀ ≤ g₁) (hxT : x ≤ T)
    (hU : 0 ≤ U) (hUV : U ≤ V) (hV : D * ((1 + T) ^ p + g₁ ^ 2) * V ≤ u) :
    D * ((1 + x) ^ p + g₀ ^ 2) * U ≤ u := by
  have hPow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + x)
    (by linarith only [hxT] : 1 + x ≤ 1 + T) (zero_le_one.trans hp)
  have hSq := pow_le_pow_left₀ hg₀ hg 2
  have hCoefficient : 0 ≤ D * ((1 + T) ^ p + g₁ ^ 2) :=
    mul_nonneg hD (add_nonneg (Real.rpow_nonneg (by linarith only [hxT, hx]) _) (sq_nonneg _))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hPow hSq) hD) hUV hU
    hCoefficient).trans hV

/-- Small slope at the child scale bounds the physical transverse displacement at twice that lag. -/
theorem center_parent_slope_bound (μ : PtNorm 1) (t : ℝ) {l D p x g us u : ℝ}
    (hl : 0 < l) (hD : 1 ≤ D) (hp : 1 ≤ p) (hx : 0 ≤ x) (hu : us ≤ u)
    (hSmall : D * ((1 + x) ^ p + g ^ 2) * scaleU μ l t ≤ us) :
    x * scaleW μ (2 * l) t ≤ u * (2 * l) := by
  have hpw := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + x by linarith) hp
  rw [Real.rpow_one] at hpw
  have hxD : x ≤ D * ((1 + x) ^ p + g ^ 2) := calc
    _ ≤ (1 + x) ^ p := (le_add_of_nonneg_left zero_le_one).trans hpw
    _ ≤ _ := (le_add_of_nonneg_right (sq_nonneg g)).trans (le_mul_of_one_le_left (by positivity) hD)
  have hChild := (mul_le_mul_of_nonneg_right hxD (scaleU_pos μ hl t).le).trans hSmall
  change x * (scaleW μ l t / l) ≤ us at hChild
  rw [← mul_div_assoc, div_le_iff₀ hl] at hChild
  have hScale := (center_scaleW_compare μ t hl (show l ≤ 2 * l by linarith)).2
  rw [mul_div_cancel_right₀ _ hl.ne'] at hScale
  calc
    _ ≤ x * (2 * scaleW μ l t) := mul_le_mul_of_nonneg_left hScale hx
    _ = 2 * (x * scaleW μ l t) := by ring
    _ ≤ 2 * (us * l) := mul_le_mul_of_nonneg_left hChild (by norm_num)
    _ ≤ 2 * (u * l) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hl.le) (by norm_num)
    _ = _ := by ring

/-- Reversing the side interchanges its two offsets without changing the normalized distances. -/
theorem center_normalized_offsets (μ : PtNorm 1) (t : ℝ) (reverse : Bool) (l : ℝ)
    (x₀ x₁ x₂ base far : Vertex 1)
    (hbase : (if reverse then x₂ else x₀) = base)
    (hfar : (if reverse then x₀ else x₂) = far) :
    let wL := lineOffset t 0 (x₁ - x₀)
    let wR := lineOffset t 0 (x₂ - x₁)
    let w₁ := if reverse then wR else wL
    let w₂ := if reverse then wL else wR
    |w₁| / scaleW μ l t = |lineOffset t 0 (x₁ - base)| / scaleW μ l t ∧
    |w₁ + w₂| / scaleW μ (2 * l) t =
      |lineOffset t 0 (far - base)| / scaleW μ (2 * l) t := by
  have hs (y z : Vertex 1) : |lineOffset t 0 (y - z)| = |lineOffset t 0 (z - y)| := by
    rw [← lineOffset_sub t 0 z y, ← lineOffset_sub t 0 y z, abs_sub_comm]
  have hsum : lineOffset t 0 (x₁ - x₀) + lineOffset t 0 (x₂ - x₁) =
      lineOffset t 0 (x₂ - x₀) := by
    rw [← lineOffset_sub t 0 x₀ x₁, ← lineOffset_sub t 0 x₁ x₂, ← lineOffset_sub t 0 x₀ x₂]
    ring
  cases reverse
  · simp only [Bool.false_eq_true, ite_false] at hbase hfar
    subst base
    subst far
    simp only [Bool.false_eq_true, ite_false, hsum, and_self]
  · simp only [ite_true] at hbase hfar
    simp only [ite_true, ← hbase, ← hfar, add_comm (lineOffset t 0 (x₂ - x₁)), hsum]
    exact ⟨congrArg (· / scaleW μ l t) (hs x₂ x₁),
      congrArg (· / scaleW μ (2 * l) t) (hs x₂ x₀)⟩

end FPPCurvature
