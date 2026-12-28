/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RingDB
public import LeanPool.MandelbrotLocalConnectivity.RingDA

/-! # The ring definition of quasiconformality, 3: the dilatation at a point of differentiability

`dil_pt`: if `h` satisfies the ring definition with the constant `κ` and has the real derivative
`D` at `z`, `det D ≠ 0`, then `|D v|² ≤ κ |det D| |v|²`. The test rings of `test_ring`, scaled
down
to `z`, are compared with their images; no limit of moduli and no orientation is needed. -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.RingD
open MLC.CoverFacts MLC.QcCompo MLC.Gehr MLC.BersR MLC.Annul
open MLC.Funnel (S isOpen_S)

/-- a function that changes by `±1` takes all values modulo `1` -/
lemma hit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {n : ℤ} (hn : n = 1 ∨ n = -1)
    (h : f 1 = f 0 + n) (c : ℝ) : ∃ x ∈ Icc (0 : ℝ) 1, ∃ j : ℤ, f x = c + j :=
  by
  rcases hn with rfl | rfl
  · obtain ⟨x, hx, h1⟩ :=
      intermediate_value_Icc zero_le_one hf
        (show c + (⌈f 0 - c⌉ : ℝ) ∈ Icc (f 0) (f 1) from
          ⟨by linarith [Int.le_ceil (f 0 - c)],
            by rw [h]; push_cast; linarith [Int.ceil_lt_add_one (f 0 - c)]⟩)
    exact ⟨x, hx, _, h1⟩
  · obtain ⟨x, hx, h1⟩ :=
      intermediate_value_Icc' zero_le_one hf
        (show c + (⌊f 0 - c⌋ : ℝ) ∈ Icc (f 1) (f 0) from
          ⟨by rw [h]; push_cast; linarith [Int.lt_floor_add_one (f 0 - c)], by
            linarith [Int.floor_le (f 0 - c)]⟩)
    exact ⟨x, hx, _, h1⟩

lemma ex_quarter {z : ℂ} {j : ℤ} (h : z.re = 1 / 4 + j) :
    ex z = -((Real.exp (2 * π * z.im) : ℝ) * I) :=
  by
  have h1 : z = (1 / 4 + z.im * I) + (j : ℤ) := by apply Complex.ext <;> simp [h]
  have h2 : -(2 * π * I) * (1 / 4 + z.im * I) = (2 * π * z.im : ℝ) + -(π / 2 * I) := by
    push_cast; linear_combination (-(2 * π * z.im) : ℂ) * I_sq
  rw [h1, ex_add, ex, h2, exp_add, exp_neg, exp_pi_div_two_mul_I, inv_I]; simp

lemma ex_three {z : ℂ} {j : ℤ} (h : z.re = 3 / 4 + j) :
    ex z = (Real.exp (2 * π * z.im) : ℝ) * I :=
  by
  have h1 : z = (z - 1 / 2) + 1 / 2 := by ring
  have h2 : (z - 1 / 2).re = 1 / 4 + j := by rw [sub_re, h]; norm_num; ring
  have h3 : (z - 1 / 2).im = z.im := by simp
  have h4 := ex_quarter h2
  rw [h3] at h4
  have h5 : ex z = ex (z - 1 / 2) * exp (-(π * I)) := by rw [ex, ex, ← exp_add]; congr 1; ring
  rw [h5, h4, exp_neg, exp_pi_mul_I]; norm_num

/-- the closed annulus -/
def Uac (b : ℝ) : Set ℂ := {w | Real.exp (-b) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp b}

lemma Uac_compact (b : ℝ) : IsCompact (Uac b) :=
  by
  refine
    (isCompact_closedBall (0 : ℂ) (Real.exp b)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun w hw => ?_
  rw [mem_closedBall_zero_iff]; exact hw.2

/--
on a small scale `g` is close to its derivative on a compact set `K`, and the image of `K` lies in
the image of a neighbourhood `O` of `K` under the derivative
-/
lemma small_scale {g : ℂ → ℂ} {T : ℂ →L[ℝ] ℂ} (hT : HasFDerivAt g T 0) (hdet : T.det ≠ 0)
    {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) {τ : ℝ} (hτ : 0 < τ) :
    ∃ r : ℝ,
      0 < r ∧
        ∀ p ∈ K,
          ‖g (r * p) - g 0 - r * T p‖ ≤ r * (τ / 2) ∧
            g (r * p) ∈ (fun x => g 0 + x) '' ((r • T) '' O) :=
  by
  obtain ⟨η, hη, h1⟩ := hK.exists_thickening_subset_open hO hKO
  obtain ⟨C₀, hC₀⟩ := hK.isBounded.exists_norm_le
  set C := |C₀| + 1
  have hC : 0 < C := by positivity
  have hCb : ∀ p ∈ K, ‖p‖ ≤ C := fun p hp =>
    (hC₀ p hp).trans ((le_abs_self _).trans (by simp only [C]; linarith))
  set T' := T.toContinuousLinearEquivOfDetNeZero hdet
  have hT' : ∀ x, T (T'.symm x) = x := fun x => T'.apply_symm_apply x
  set N := ‖(T'.symm : ℂ →L[ℝ] ℂ)‖ + 1
  have hN : 0 < N := by positivity
  have hNb : ∀ x, ‖T'.symm x‖ ≤ N * ‖x‖ := fun x =>
    ((T'.symm : ℂ →L[ℝ] ℂ).le_opNorm x).trans (by gcongr; simp only [N]; linarith)
  set ε := min (η / (2 * N * C)) (τ / (2 * C))
  have hε : 0 < ε := by positivity
  have e1 : N * (ε * C) < η := by
    calc
      N * (ε * C) ≤ N * (η / (2 * N * C) * C) := by gcongr; exact min_le_left _ _
      _ = η / 2 := by field_simp
      _ < η := by linarith
  have e2 : ε * C ≤ τ / 2 := by
    calc
      ε * C ≤ τ / (2 * C) * C := by gcongr; exact min_le_right _ _
      _ = τ / 2 := by field_simp
  obtain ⟨ρ₀, hρ₀, h2⟩ :=
    Metric.eventually_nhds_iff.1 ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hT).def hε)
  set r := ρ₀ / (2 * C)
  have hr : 0 < r := by positivity
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hlin : ∀ p ∈ K, ‖g (r * p) - g 0 - r * T p‖ ≤ r * (ε * C) := fun p hp =>
    by
    have k1 : ‖(r : ℂ) * p‖ = r * ‖p‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    have k2 := hCb p hp
    have k3 :=
      h2 (y := (r : ℂ) * p)
        (by
          rw [dist_zero_right, k1]
          calc
            r * ‖p‖ ≤ r * C := by gcongr
            _ = ρ₀ / 2 := by simp only [r]; field_simp
            _ < ρ₀ := by linarith)
    rw [zero_add, k1, show (r : ℂ) * p = r • p from (real_smul).symm, T.map_smul, real_smul,
      real_smul] at k3
    refine k3.trans ?_
    calc
      ε * (r * ‖p‖) ≤ ε * (r * C) := by gcongr
      _ = _ := by ring
  refine ⟨r, hr, fun p hp => ⟨(hlin p hp).trans (by gcongr), ?_⟩⟩
  set x := (g (r * p) - g 0 - r * T p) / r with hxd
  have hx : ‖x‖ ≤ ε * C := by
    rw [hxd, norm_div, norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr];
    linarith [hlin p hp]
  refine ⟨_, ⟨p + T'.symm x, h1 (mem_thickening_iff.2 ⟨p, hp, ?_⟩), rfl⟩, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left]
    exact ((hNb x).trans (by gcongr)).trans_lt e1
  · change g 0 + r • T (p + T'.symm x) = g (r * p)
    have h3 : (r : ℂ) * x = g (r * p) - g 0 - r * T p := by rw [hxd, mul_div_cancel₀ _ hrc]
    rw [map_add, hT', real_smul, mul_add, h3]; ring

lemma scale_volume (T : ℂ →L[ℝ] ℂ) {O : Set ℂ} {r A : ℝ} (hr : 0 < r)
    (hO : volume O ≤ ENNReal.ofReal A) (x₀ : ℂ) :
    volume ((fun x => x₀ + x) '' ((r • T) '' O)) ≤ ENNReal.ofReal (r ^ 2 * |T.det| * A) :=
  by
  rw [image_add_left, measure_preimage_add, Measure.addHaar_image_continuousLinearMap]
  have k2 : LinearMap.det ((r • T : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = r ^ 2 * T.det := by
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      Complex.finrank_real_complex]
  rw [k2, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2),
    ENNReal.ofReal_mul (p := r ^ 2 * |T.det|) (by positivity)]
  exact mul_le_mul_right hO _

lemma far_points {g : ℂ → ℂ} {T : ℂ →L[ℝ] ℂ} {r τ : ℝ} (hr : 0 < r) {p₁ p₂ : ℂ}
    (b1 : ‖g (r * p₁) - g 0 - r * T p₁‖ ≤ r * (τ / 2))
    (b2 : ‖g (r * p₂) - g 0 - r * T p₂‖ ≤ r * (τ / 2)) (q : ‖p₁ - p₂ - π‖ ≤ τ) :
    r * (π * ‖T 1‖ - (‖T‖ + 1) * τ) ≤ ‖g (r * p₁) - g (r * p₂)‖ :=
  by
  have hp := Real.pi_pos
  have b3 : π * ‖T 1‖ - ‖T‖ * τ ≤ ‖T (p₁ - p₂)‖ :=
    by
    have c1 : T (p₁ - p₂) = π * T 1 + T (p₁ - p₂ - π) := by
      rw [map_sub T (p₁ - p₂) π,
        show T (π : ℂ) = π * T 1 by rw [← real_smul, ← T.map_smul, real_smul, mul_one]];
      ring
    have c2 : ‖(π : ℂ) * T 1‖ = π * ‖T 1‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hp.le]
    have c3 : ‖T (p₁ - p₂ - π)‖ ≤ ‖T‖ * τ := (T.le_opNorm _).trans (by gcongr)
    have c4 := norm_sub_le_norm_add (π * T 1) (T (p₁ - p₂ - π))
    rw [c1]; rw [c2] at c4; linarith
  have b4 :
    r * T (p₁ - p₂) =
      (g (r * p₁) - g (r * p₂)) -
        ((g (r * p₁) - g 0 - r * T p₁) - (g (r * p₂) - g 0 - r * T p₂)) :=
    by rw [map_sub]; ring
  have b5 : r * ‖T (p₁ - p₂)‖ ≤ ‖g (r * p₁) - g (r * p₂)‖ + (r * (τ / 2) + r * (τ / 2)) :=
    by
    have c1 : ‖(r : ℂ) * T (p₁ - p₂)‖ = r * ‖T (p₁ - p₂)‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    rw [← c1, b4]
    exact
      (norm_sub_le _ _).trans (by gcongr; exact (norm_sub_le _ _).trans (add_le_add b1 b2))
  have b7 : r * (π * ‖T 1‖ - ‖T‖ * τ) ≤ r * ‖T (p₁ - p₂)‖ := by gcongr
  linarith

lemma rad_div (s : ℝ) : rad (s / (2 * π)) = Real.exp s := by
  have := Real.pi_pos; rw [rad]; congr 1; field_simp

lemma Ra_Uan {t : ℝ} {w : ℂ} (hw : w ∈ Ra (t / π)) :
    (Real.exp (-t) : ℂ) * w ∈ Uan t :=
  by
  have hp := Real.pi_pos
  have h3 : Real.exp (2 * π * (t / π)) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have w2 := hw.2
  rw [h3] at w2
  have h4 : Real.exp (-t) * (Real.exp t * Real.exp t) = Real.exp t := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  change _ < ‖_‖ ∧ ‖_‖ < _
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ⟨lt_mul_of_one_lt_right (Real.exp_pos _) hw.1, by rw [← h4]; gcongr⟩

lemma Rg_Uac {t b : ℝ} {w : ℂ} (hw : w ∈ Rg ((t - b) / (2 * π)) ((t + b) / (2 * π))) :
    (Real.exp (-t) : ℂ) * w ∈ Uac b :=
  by
  have w1 := hw.1; have w2 := hw.2
  rw [rad_div] at w1 w2
  change _ ≤ ‖_‖ ∧ ‖_‖ ≤ _
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  constructor
  · calc
      Real.exp (-b) = Real.exp (-t) * Real.exp (t - b) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ Real.exp (-t) * Real.exp (t + b) := by gcongr
      _ = Real.exp b := by rw [← Real.exp_add]; congr 1; ring

/--
an essential curve of the image of a ring about the circle contains the images of points of the
two half-axes `i ℝ₊`, `-i ℝ₊`
-/
lemma two_points {L : ℂ → ℂ} {H t b : ℝ} {n : ℤ} (hn : n = 1 ∨ n = -1)
    (a2 : ContinuousOn L (S H))
    (a3 : ∀ v ∈ S H, (t - b) / (2 * π) < (L v).im ∧ (L v).im < (t + b) / (2 * π))
    (a5 : ∀ v ∈ S H, L (v + 1) = L v + n) {y : ℝ} (hy : y ∈ Ioo 0 H) :
    ∃ x₁ ∈ Icc (0 : ℝ) 1,
      ∃ x₂ ∈ Icc (0 : ℝ) 1,
        ∃ ρ₁ ρ₂ : ℝ,
          0 < ρ₁ ∧
            0 < ρ₂ ∧
              (ρ₁ : ℂ) * I ∈ Uac b ∧
                -((ρ₂ : ℂ) * I) ∈ Uac b ∧
                  (Real.exp (-t) : ℂ) * ex (L (ln y x₁)) = ρ₁ * I ∧
                    (Real.exp (-t) : ℂ) * ex (L (ln y x₂)) = -(ρ₂ * I) :=
  by
  have hSy : ∀ x : ℝ, ln y x ∈ S H := fun x => by
    change _ < (ln _ x).im ∧ (ln _ x).im < _
    rw [ln_im]; exact hy
  have k1 : ContinuousOn (fun x : ℝ => (L (ln y x)).re) (Icc 0 1) :=
    continuous_re.comp_continuousOn (a2.comp (ln_cont y).continuousOn fun x _ => hSy x)
  have k2 : (L (ln y 1)).re = (L (ln y 0)).re + n :=
    by
    have : ln y 1 = ln y 0 + 1 := by simp [ln]; ring
    rw [this, a5 _ (hSy 0)]; simp
  obtain ⟨x₁, hx₁, j₁, h3⟩ := hit k1 hn k2 (3 / 4)
  obtain ⟨x₂, hx₂, j₂, h4⟩ := hit k1 hn k2 (1 / 4)
  have m1 := Rg_Uac (ex_Rg.2 (a3 _ (hSy x₁))); have m2 := Rg_Uac (ex_Rg.2 (a3 _ (hSy x₂)))
  have r1 :
    (Real.exp (-t) : ℂ) * ex (L (ln y x₁)) =
      ((Real.exp (-t) * Real.exp (2 * π * (L (ln y x₁)).im) : ℝ) : ℂ) * I :=
    by rw [ex_three h3]; push_cast; ring
  have r2 :
    (Real.exp (-t) : ℂ) * ex (L (ln y x₂)) =
      -(((Real.exp (-t) * Real.exp (2 * π * (L (ln y x₂)).im) : ℝ) : ℂ) * I) :=
    by rw [ex_quarter h4]; push_cast; ring
  rw [r1] at m1; rw [r2] at m2
  exact ⟨x₁, hx₁, x₂, hx₂, _, _, by positivity, by positivity, m1, m2, r1, r2⟩

/-- the estimate from one test ring -/
lemma dil_step (hU : PlaneUnif) (hR : ExtRiemann) (hS : Schoenflies) {κ : ℝ} {g : ℂ ≃ₜ ℂ}
    (hg : Centers.Qc κ g) {T : ℂ →L[ℝ] ℂ} (hT : HasFDerivAt g T 0) (hdet : T.det ≠ 0)
    {τ t b : ℝ} {F : ℂ → ℂ} (hτ : 0 < τ) (hb : 0 < b) (hbt : b < t)
    (f1 : DifferentiableOn ℂ F (Uan t)) (f2 : InjOn F (Uan t))
    (f3 : volume (F '' Uan t) ≤ ENNReal.ofReal (4 * π * t * (1 + τ)))
    (f4 :
      ∀ ρ ρ' : ℝ,
        0 < ρ →
          0 < ρ' →
            (ρ : ℂ) * I ∈ Uan t →
              -((ρ' : ℂ) * I) ∈ Uan t → ‖F (ρ * I) - F (-(ρ' * I)) - π‖ ≤ τ)
    {D : ℝ} (hD : 0 < D) (hDd : D = π * ‖T 1‖ - (‖T‖ + 1) * τ) :
    D ^ 2 * b ≤ κ * |T.det| * π ^ 2 * (1 + τ) * t :=
  by
  have hp := Real.pi_pos
  have ht : 0 < t := hb.trans hbt
  have hcs : Uac b ⊆ Uan t := fun w hw =>
    ⟨(Real.exp_lt_exp.2 (by linarith)).trans_le hw.1, hw.2.trans_lt (Real.exp_lt_exp.2 hbt)⟩
  have hKc : IsCompact (F '' Uac b) :=
    (Uac_compact b).image_of_continuousOn (f1.continuousOn.mono hcs)
  have hO : IsOpen (F '' Uan t) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (Uan_open t) f1.continuousOn f2
      rfl
  obtain ⟨r, hr, hsc⟩ := small_scale hT hdet hKc hO (image_mono hcs) hτ
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have htc : (Real.exp (-t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-t)).ne'
  have c : Chart (fun w => (r : ℂ) * F ((Real.exp (-t) : ℂ) * w)) (t / π) :=
    ⟨by positivity,
      (differentiableOn_const _).mul (f1.comp (by fun_prop) fun w hw => Ra_Uan hw),
      fun w hw w' hw' h =>
      mul_left_cancel₀ htc (f2 (Ra_Uan hw) (Ra_Uan hw') (mul_left_cancel₀ hrc h))⟩
  obtain ⟨e', L, H, n, hn, c', a1, a2, a3, a4, a5, a6⟩ :=
    sub_ring hU hR hS g c (α := (t - b) / (2 * π)) (β := (t + b) / (2 * π))
      (div_pos (by linarith) (by positivity))
      (div_lt_div_of_pos_right (by linarith) (by positivity))
      (by rw [div_lt_div_iff₀ (by positivity) hp]; nlinarith)
  have hmod := a6 κ hg
  rw [show (t + b) / (2 * π) - (t - b) / (2 * π) = b / π by field_simp; ring] at hmod
  have hH := c'.pos
  have hκ : 0 < κ := pos_of_mul_pos_left ((div_pos hb hp).trans_le hmod) hH.le
  have harea :
    volume (e' '' Ra H) ≤ ENNReal.ofReal (r ^ 2 * |T.det| * (4 * π * t * (1 + τ))) :=
    by
    refine (measure_mono ?_).trans (scale_volume T hr f3 (g 0))
    rw [a1]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (hsc _ (mem_image_of_mem F (Rg_Uac hw))).2
  have hpts :
    ∀ y ∈ Ioo 0 H,
      ∃ x₁ ∈ Icc (0 : ℝ) 1,
        ∃ x₂ ∈ Icc (0 : ℝ) 1, r * D ≤ ‖e' (ex (ln y x₁)) - e' (ex (ln y x₂))‖ :=
    fun y hy =>
    by
    have hSy : ∀ x : ℝ, ln y x ∈ S H := fun x => by
      change _ < (ln _ x).im ∧ (ln _ x).im < _; rw [ln_im]; exact hy
    obtain ⟨x₁, hx₁, x₂, hx₂, ρ₁, ρ₂, h1, h2, m1, m2, r1, r2⟩ := two_points hn a2 a3 a5 hy
    refine ⟨x₁, hx₁, x₂, hx₂, ?_⟩
    rw [a4 _ (hSy _), a4 _ (hSy _), r1, r2, hDd]
    exact
      far_points hr (hsc _ (mem_image_of_mem F m1)).1 (hsc _ (mem_image_of_mem F m2)).1
        (f4 ρ₁ ρ₂ h1 h2 (hcs m1) (hcs m2))
  have hfin := ring_area c' (mul_pos hr hD) (by positivity) hpts harea
  have h3 : D ^ 2 * H ≤ |T.det| * (π * t * (1 + τ)) :=
    by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * r ^ 2 by positivity)
    linarith
  calc
    D ^ 2 * b = π * (D ^ 2 * (b / π)) := by field_simp
    _ ≤ π * (D ^ 2 * (κ * H)) := by gcongr
    _ = π * κ * (D ^ 2 * H) := by ring
    _ ≤ π * κ * (|T.det| * (π * t * (1 + τ))) := by gcongr
    _ = _ := by ring

/-- the dilatation at `0`, in the direction of the real axis -/
theorem dil_zero (hU : PlaneUnif) (hR : ExtRiemann) (hS : Schoenflies) {κ : ℝ} {g : ℂ ≃ₜ ℂ}
    (hg : Centers.Qc κ g) {T : ℂ →L[ℝ] ℂ} (hT : HasFDerivAt g T 0) (hdet : T.det ≠ 0) :
    ‖T 1‖ ^ 2 ≤ κ * |T.det| := by
  have hp := Real.pi_pos
  have h1 : 0 < ‖T 1‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := (T.toContinuousLinearEquivOfDetNeZero hdet).map_eq_zero_iff (x := (1 : ℂ))
    exact one_ne_zero (this.1 h)
  have key :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), (π * ‖T 1‖ - (‖T‖ + 1) * τ) ^ 2 ≤ κ * |T.det| * π ^ 2 * (1 + τ) :=
    by
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < π * ‖T 1‖ - (‖T‖ + 1) * τ :=
      (Continuous.tendsto' (by fun_prop) 0 (π * ‖T 1‖) (by simp)).eventually_const_lt
        (by positivity)
    filter_upwards [nhdsWithin_le_nhds h2,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with τ hD hτ
    obtain ⟨t, ht, F, f1, f2, f3, f4⟩ := test_ring hτ.1 hτ.2.le
    have h3 :
      ∀ b ∈ Ioo 0 t,
        (π * ‖T 1‖ - (‖T‖ + 1) * τ) ^ 2 * b ≤ κ * |T.det| * π ^ 2 * (1 + τ) * t :=
      fun b hb => dil_step hU hR hS hg hT hdet hτ.1 hb.1 hb.2 f1 f2 f3 f4 hD rfl
    refine le_of_mul_le_mul_right ?_ ht
    have h4 :
      Tendsto (fun b : ℝ => (π * ‖T 1‖ - (‖T‖ + 1) * τ) ^ 2 * b) (𝓝[<] t)
        (𝓝 ((π * ‖T 1‖ - (‖T‖ + 1) * τ) ^ 2 * t)) :=
      (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto h4 (mem_of_superset (Ioo_mem_nhdsLT ht) h3)
  have h2 :
    Tendsto (fun τ : ℝ => (π * ‖T 1‖ - (‖T‖ + 1) * τ) ^ 2) (𝓝[>] 0) (𝓝 ((π * ‖T 1‖) ^ 2)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have h3 :
    Tendsto (fun τ : ℝ => κ * |T.det| * π ^ 2 * (1 + τ)) (𝓝[>] 0)
      (𝓝 (κ * |T.det| * π ^ 2)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have h4 := le_of_tendsto_of_tendsto h2 h3 key
  refine le_of_mul_le_mul_left ?_ (show 0 < π ^ 2 by positivity)
  linarith

/-- quasiconformality is invariant under similarities of the source -/
lemma qc_affine {κ : ℝ} {h : ℂ ≃ₜ ℂ} (hh : Centers.Qc κ h) (z₀ : ℂ) {v : ℂ} (hv : v ≠ 0) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ p, g p = h (z₀ + v * p)) ∧ Centers.Qc κ g :=
  by
  refine
    ⟨((Homeomorph.mulLeft₀ v hv).trans (Homeomorph.addLeft z₀)).trans h, fun p => rfl,
      fun R R' e e' hR hR' he hei he' hei' him => ?_⟩
  refine
    hh R R' (fun w => z₀ + v * e w) e' hR hR'
      ((differentiableOn_const _).add ((differentiableOn_const _).mul he))
      (fun w hw w' hw' h => hei hw hw' (mul_left_cancel₀ hv (add_left_cancel h))) he' hei'
      ?_
  rw [← him, image_image, image_image]; rfl

/-- **the dilatation at a point of differentiability** -/
theorem dil_pt (hU : PlaneUnif) (hR : ExtRiemann) (hS : Schoenflies) {κ : ℝ} {h : ℂ ≃ₜ ℂ}
    (hh : Centers.Qc κ h) {D : ℂ →L[ℝ] ℂ} {z : ℂ} (hD : HasFDerivAt h D z)
    (hdet : D.det ≠ 0) (v : ℂ) : ‖D v‖ ^ 2 ≤ κ * |D.det| * ‖v‖ ^ 2 :=
  by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨g, hg, hgq⟩ := qc_affine hh z hv
  have h1 : HasFDerivAt (fun p : ℂ => z + v * p) (wir v 0) 0 :=
    by
    have : HasDerivAt (fun p : ℂ => z + v * p) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul v).const_add z
    exact
      (this.hasFDerivAt.restrictScalars ℝ).congr_fderiv
        (by ext v; simp [wir_apply, mul_comm])
  have h2 : HasFDerivAt g (D.comp (wir v 0)) 0 :=
    by
    have e : (g : ℂ → ℂ) = h ∘ fun p => z + v * p := funext hg
    rw [e]; exact HasFDerivAt.comp 0 (by simpa using hD) h1
  have h3 : (D.comp (wir v 0)).det = D.det * ‖v‖ ^ 2 :=
    by
    have : (wir v 0).det = ‖v‖ ^ 2 := by rw [det_wir]; simp
    rw [← this]; exact LinearMap.det_comp _ _
  have hv0 := norm_pos_iff.2 hv
  have h4 := dil_zero hU hR hS hgq h2 (by rw [h3]; positivity)
  rw [h3, abs_mul, abs_of_pos (by positivity : 0 < ‖v‖ ^ 2)] at h4
  have h5 : (D.comp (wir v 0)) 1 = D v := by rw [ContinuousLinearMap.comp_apply, wir_apply]; simp
  rw [h5] at h4; linarith

end MLC.RingD
