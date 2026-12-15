/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.SmoothedPolygons.Ch2.Reinhardt.Geometry

/-!
# Polar coordinates for the boundary of a centrally symmetric convex disk

The disk's gauge parametrizes the boundary by angle. The determinant and periodicity lemmas
describe how this parametrization behaves under rotation.
-/

@[expose] public section

namespace SmoothedPolygons

open MeasureTheory Set Matrix Real Filter Topology
open scoped Pointwise

/-! ### The boundary in polar coordinates -/

/-- The direction `e(θ) = (cos θ, sin θ)`. -/
noncomputable def reinDir (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

/-- The boundary point of `K` in the direction `θ`, `e(θ)/g_K(e(θ))` (`g_K` the gauge). -/
noncomputable def reinBd (K : Set (Fin 2 → ℝ)) (θ : ℝ) : Fin 2 → ℝ :=
  (gauge K (reinDir θ))⁻¹ • reinDir θ

lemma rein_det2_dir (α β : ℝ) : det2 (reinDir α) (reinDir β) = Real.sin (β - α) := by
  simp only [reinDir, det2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_sub]
  ring

lemma rein_dir_ne_zero (θ : ℝ) : reinDir θ ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [reinDir, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply] at h0 h1
  have := Real.sin_sq_add_cos_sq θ
  rw [h0, h1] at this; norm_num at this

lemma rein_nhds_zero {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) : K ∈ 𝓝 (0 : Fin 2 → ℝ) :=
  mem_interior_iff_mem_nhds.1 (rein_zero_mem_interior hK)

lemma rein_gauge_pos {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < gauge K x :=
  (gauge_pos (absorbent_nhds_zero (rein_nhds_zero hK))
    (NormedSpace.isVonNBounded_iff ℝ |>.2 hK.2.1.isBounded)).2 hx

lemma rein_gauge_smul {K : Set (Fin 2 → ℝ)} {r : ℝ} (hr : 0 ≤ r) (x : Fin 2 → ℝ) :
    gauge K (r • x) = r * gauge K x := by
  rw [gauge_smul_of_nonneg hr, smul_eq_mul]

lemma rein_bd_mem_frontier {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) (θ : ℝ) :
    reinBd K θ ∈ frontier K := by
  rw [← gauge_eq_one_iff_mem_frontier hK.1 (rein_nhds_zero hK), reinBd,
    rein_gauge_smul (inv_nonneg.2 (gauge_nonneg _))]
  exact inv_mul_cancel₀ (rein_gauge_pos hK (rein_dir_ne_zero θ)).ne'

lemma rein_continuous_dir : Continuous reinDir := by
  unfold reinDir; fun_prop

lemma rein_continuous_bd {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) : Continuous (reinBd K) := by
  have hg := (continuous_gauge hK.1 (rein_nhds_zero hK)).comp rein_continuous_dir
  refine (hg.inv₀ fun θ ↦ (rein_gauge_pos hK (rein_dir_ne_zero θ)).ne').smul rein_continuous_dir

lemma rein_bd_add_two_pi (K : Set (Fin 2 → ℝ)) (θ : ℝ) :
    reinBd K (θ + 2 * π) = reinBd K θ := by
  simp only [reinBd, reinDir, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A boundary point on the ray in the direction `θ` is the point `reinBd K θ`. -/
lemma rein_eq_bd {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {u : Fin 2 → ℝ} (hu : u ∈ frontier K)
    {r θ : ℝ} (hr : 0 < r) (h : u = r • reinDir θ) : u = reinBd K θ := by
  rw [← gauge_eq_one_iff_mem_frontier hK.1 (rein_nhds_zero hK), h, rein_gauge_smul hr.le] at hu
  have hg := rein_gauge_pos hK (rein_dir_ne_zero θ)
  rw [h, reinBd]
  congr 1
  field_simp
  linarith

/-- Polar coordinates of a nonzero point. -/
lemma rein_exists_polar {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ θ, u = r • reinDir θ := by
  set z : ℂ := ⟨u 0, u 1⟩
  have hz : z ≠ 0 := by
    intro h
    apply hu
    ext i; fin_cases i
    · simpa [z] using congrArg Complex.re h
    · simpa [z] using congrArg Complex.im h
  refine ⟨‖z‖, norm_pos_iff.2 hz, Complex.arg z, ?_⟩
  ext i; fin_cases i
  · simp only [reinDir, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    rw [Complex.norm_mul_cos_arg]
  · simp only [reinDir, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Complex.norm_mul_sin_arg]

lemma rein_frontier_eq_bd {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {u : Fin 2 → ℝ}
    (hu : u ∈ frontier K) : ∃ θ, u = reinBd K θ := by
  have hu0 : u ≠ 0 := by
    rintro rfl; exact hu.2 (rein_zero_mem_interior hK)
  obtain ⟨r, hr, θ, h⟩ := rein_exists_polar hu0
  exact ⟨θ, rein_eq_bd hK hu hr h⟩

lemma rein_det2_bd {K : Set (Fin 2 → ℝ)} (α β : ℝ) :
    det2 (reinBd K α) (reinBd K β) =
      (gauge K (reinDir α))⁻¹ * (gauge K (reinDir β))⁻¹ * Real.sin (β - α) := by
  rw [reinBd, reinBd, rein_det2_smul_left, rein_det2_smul_right, rein_det2_dir]; ring

lemma rein_det2_bd_pos_iff {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) (α β : ℝ) :
    0 < det2 (reinBd K α) (reinBd K β) ↔ 0 < Real.sin (β - α) := by
  rw [rein_det2_bd]
  have h1 := inv_pos.2 (rein_gauge_pos hK (rein_dir_ne_zero α))
  have h2 := inv_pos.2 (rein_gauge_pos hK (rein_dir_ne_zero β))
  constructor
  · intro h; exact pos_of_mul_pos_right h (mul_pos h1 h2).le
  · intro h; positivity

lemma rein_bd_inj {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {α β : ℝ}
    (h : reinBd K α = reinBd K β) : ∃ k : ℤ, β = α + k * (2 * π) := by
  have h1 := inv_pos.2 (rein_gauge_pos hK (rein_dir_ne_zero α))
  have h2 := inv_pos.2 (rein_gauge_pos hK (rein_dir_ne_zero β))
  set gα := (gauge K (reinDir α))⁻¹
  set gβ := (gauge K (reinDir β))⁻¹
  have e0 : gα * Real.cos α = gβ * Real.cos β := by
    have := congrFun h 0; simp only [reinBd, Pi.smul_apply, smul_eq_mul] at this; exact this
  have e1 : gα * Real.sin α = gβ * Real.sin β := by
    have := congrFun h 1; simp only [reinBd, Pi.smul_apply, smul_eq_mul] at this; exact this
  have hs : gα * Real.sin (β - α) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.sin β * e0 - Real.cos β * e1
  have hc : gα * Real.cos (β - α) = gβ := by
    rw [Real.cos_sub]
    linear_combination Real.cos β * e0 + Real.sin β * e1 + gβ * Real.sin_sq_add_cos_sq β
  have hs' : Real.sin (β - α) = 0 := (mul_eq_zero.1 hs).resolve_left h1.ne'
  have hc' : 0 < Real.cos (β - α) := by
    have : 0 < gα * Real.cos (β - α) := hc ▸ h2
    exact pos_of_mul_pos_right this h1.le
  have hcos : Real.cos (β - α) = 1 := by
    have := Real.sin_sq_add_cos_sq (β - α)
    rw [hs'] at this
    nlinarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hcos
  exact ⟨n, by linarith⟩

/-- Two boundary points on the same ray coincide. -/
lemma rein_frontier_ray {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {u : Fin 2 → ℝ}
    (hu : u ∈ frontier K) {c : ℝ} (hc : 0 < c) (h : c • u ∈ frontier K) : c = 1 := by
  rw [← gauge_eq_one_iff_mem_frontier hK.1 (rein_nhds_zero hK)] at hu h
  rw [rein_gauge_smul hc.le, hu, mul_one] at h
  exact h

/-- Two boundary points `u, x` with `det(u, x) = 0` and `x` not opposite to `u` coincide. -/
lemma rein_frontier_eq_of_det2 {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {u x w : Fin 2 → ℝ}
    (hu : u ∈ frontier K) (hx : x ∈ frontier K) (hw : 0 < det2 u w) (hux : det2 u x = 0)
    (hxw : 0 ≤ det2 x w) : x = u := by
  have hcr := rein_cramer u w x
  rw [hux, zero_smul, add_zero] at hcr
  obtain ⟨c, hcdef⟩ : ∃ c, c = det2 x w / det2 u w := ⟨_, rfl⟩
  have hxc : x = c • u := by
    rw [show c • u = (det2 u w)⁻¹ • (det2 x w • u) by rw [hcdef, smul_smul, div_eq_inv_mul],
      ← hcr, smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
  have hc0 : 0 ≤ c := hcdef ▸ div_nonneg hxw hw.le
  rcases hc0.eq_or_lt with h | h
  · rw [hxc, ← h, zero_smul] at hx
    exact absurd hx (fun h' ↦ h'.2 (rein_zero_mem_interior hK))
  · have := rein_frontier_ray hK hu h (hxc ▸ hx)
    rw [hxc, this, one_smul]

lemma rein_bd_sub_int (K : Set (Fin 2 → ℝ)) (θ : ℝ) (n : ℤ) :
    reinBd K (θ - n * (2 * π)) = reinBd K θ := by
  simp only [reinBd, reinDir, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

lemma rein_exists_bd_Ico {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {u : Fin 2 → ℝ}
    (hu : u ∈ frontier K) (a : ℝ) : ∃ ψ, a ≤ ψ ∧ ψ < a + 2 * π ∧ u = reinBd K ψ := by
  obtain ⟨θ, rfl⟩ := rein_frontier_eq_bd hK hu
  have hm := toIcoMod_mem_Ico two_pi_pos a θ
  refine ⟨toIcoMod two_pi_pos a θ, hm.1, hm.2, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, rein_bd_sub_int]

lemma rein_sin_pos_iff {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 2 * π) :
    0 < Real.sin x ↔ 0 < x ∧ x < π := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne h0 (fun h' ↦ by rw [← h', Real.sin_zero] at h; exact lt_irrefl _ h), ?_⟩
    by_contra hx
    push Not at hx
    have : 0 ≤ Real.sin (x - π) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  · rintro ⟨h0, h1⟩; exact Real.sin_pos_of_pos_of_lt_pi h0 h1

lemma rein_sin_pos_iff' {x : ℝ} (h0 : -π < x) (h1 : x < π) : 0 < Real.sin x ↔ 0 < x := by
  constructor
  · intro h
    by_contra hx
    push Not at hx
    have : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at this
    linarith
  · intro h; exact Real.sin_pos_of_pos_of_lt_pi h h1

lemma rein_dir_add_pi (θ : ℝ) : reinDir (θ + π) = -reinDir θ := by
  ext i; fin_cases i <;> simp [reinDir, Real.cos_add_pi, Real.sin_add_pi]


/-! ### Angles between points -/

/-- A point of the plane as a complex number. -/
noncomputable def reinToC (v : Fin 2 → ℝ) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

lemma rein_toC_re (v : Fin 2 → ℝ) : (reinToC v).re = v 0 := by simp [reinToC]
lemma rein_toC_im (v : Fin 2 → ℝ) : (reinToC v).im = v 1 := by simp [reinToC]

lemma rein_toC_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) : reinToC x ≠ 0 := by
  intro h
  apply hx
  ext i; fin_cases i
  · simpa [rein_toC_re] using congrArg Complex.re h
  · simpa [rein_toC_im] using congrArg Complex.im h

lemma rein_continuous_toC : Continuous reinToC := by
  unfold reinToC; fun_prop

/-- The angle from `x` to `y`, in `(-π, π]`. -/
noncomputable def reinAng (x y : Fin 2 → ℝ) : ℝ := Complex.arg (reinToC y / reinToC x)

lemma rein_im_div_pos {x y : Fin 2 → ℝ} (hx : x ≠ 0) (h : 0 < det2 x y) :
    0 < (reinToC y / reinToC x).im := by
  rw [Complex.div_im, rein_toC_re, rein_toC_re, rein_toC_im, rein_toC_im, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.2 (rein_toC_ne_zero hx))
  simp only [det2] at h; linarith

/-- If `x` is on the ray of angle `θ`, then `y` is on the ray of angle `θ + reinAng x y`. -/
lemma rein_ang_spec {x y : Fin 2 → ℝ} {c θ : ℝ} (hc : 0 < c) (hx : x = c • reinDir θ)
    (hy : y ≠ 0) : ∃ r : ℝ, 0 < r ∧ y = r • reinDir (θ + reinAng x y) := by
  have hx0 : x ≠ 0 := by rw [hx]; exact smul_ne_zero hc.ne' (rein_dir_ne_zero θ)
  set w := reinToC y / reinToC x with hw
  have hw0 : w ≠ 0 := div_ne_zero (rein_toC_ne_zero hy) (rein_toC_ne_zero hx0)
  have hxc : reinToC x = (c : ℂ) * Complex.exp (θ * Complex.I) := by
    apply Complex.ext
    · rw [rein_toC_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hx]; rfl
    · rw [rein_toC_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hx]; rfl
  have hyc :
      reinToC y = ((c * ‖w‖ : ℝ) : ℂ) * Complex.exp ((θ + Complex.arg w : ℝ) * Complex.I) := by
    have h1 : reinToC y = reinToC x * w := by
      rw [hw, mul_div_cancel₀ _ (rein_toC_ne_zero hx0)]
    have hwexp := Complex.norm_mul_exp_arg_mul_I w
    rw [h1, hxc]
    nth_rewrite 1 [← hwexp]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  refine ⟨c * ‖w‖, mul_pos hc (norm_pos_iff.2 hw0), ?_⟩
  ext i; fin_cases i
  · have := congrArg Complex.re hyc
    rw [rein_toC_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    simpa [reinDir, reinAng, hw] using this
  · have := congrArg Complex.im hyc
    rw [rein_toC_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    simpa [reinDir, reinAng, hw] using this

lemma rein_continuous_ang {f g : ℝ → Fin 2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, f t ≠ 0 ∧ 0 < det2 (f t) (g t)) : Continuous fun t ↦ reinAng (f t) (g t) := by
  have hq : Continuous fun t ↦ reinToC (g t) / reinToC (f t) :=
    (rein_continuous_toC.comp hg).div (rein_continuous_toC.comp hf)
      fun t ↦ rein_toC_ne_zero (h t).1
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  refine (Complex.continuousAt_arg ?_).comp hq.continuousAt
  rw [Complex.mem_slitPlane_iff]
  exact Or.inr (rein_im_div_pos (h t).1 (h t).2).ne'

end SmoothedPolygons
