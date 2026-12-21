/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Continuum landscape global coercivity -/

@[expose] public section

namespace PathLaws.DL

private theorem log_pow_bound (v r : ℝ) (hv : 1 ≤ v) (hr : 0 ≤ r) :
    (Real.log v) ^ r ≤ (8 : ℝ) ^ r * v ^ (r / 8) := by
  have hv0 : 0 ≤ v := by linarith
  have hl : Real.log v ≤ 8 * v ^ ((1 : ℝ) / 8) := by
    have h := Real.log_le_rpow_div hv0 (by norm_num : (0 : ℝ) < 1 / 8)
    (convert h using 1; ring)
  have h := Real.rpow_le_rpow (Real.log_nonneg hv) hl hr
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (Real.rpow_nonneg hv0 _),
    ← Real.rpow_mul hv0] at h
  (convert h using 1; congr 2; ring)

/-- The logarithmic factor in DOV C:infty-blowup has a positive duration power. -/
theorem continuum_landscape_logarithmic_bound (n d : ℝ) (hn : 1 ≤ n) (hd : 0 < d)
    (hdn : d ≤ 2 * n) :
 d ^ ((1 : ℝ)/3) * (Real.log (2*n/d)) ^ ((4 : ℝ)/3) *
   (Real.log n) ^ ((2 : ℝ)/3) ≤
 (8 : ℝ) ^ ((4 : ℝ)/3) * (8 : ℝ) ^ ((2 : ℝ)/3) *
 (2 : ℝ) ^ ((1 : ℝ)/6) * n ^ ((1 : ℝ)/4) * d ^ ((1 : ℝ)/6) := by
  have hn0 : 0 ≤ n := by linarith
  have hv : 1 ≤ 2*n/d := (le_div_iff₀ hd).2 (by linarith)
  have h1 := log_pow_bound (2*n/d) (4/3) hv (by norm_num)
  have h2 := log_pow_bound n (2/3) hn (by norm_num)
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hd.le _)) h2
    (Real.rpow_nonneg (Real.log_nonneg hn) _) (by positivity : 0 ≤ d ^ ((1:ℝ)/3) * ((8:ℝ) ^
      ((4:ℝ)/3) * (2*n/d) ^ (((4:ℝ)/3)/8)))
  convert hp using 1
  rw [Real.div_rpow (by positivity : 0 ≤ 2*n) hd.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn0]
  have he1 : ((4:ℝ)/3)/8 = 1/6 := by norm_num
  have he2 : ((2:ℝ)/3)/8 = 1/12 := by norm_num
  rw [he1, he2]
  have hdexp : d ^ ((1:ℝ)/3) = d ^ ((1:ℝ)/6) * d ^ ((1:ℝ)/6) := by
    rw [← Real.rpow_add hd]
    (congr 1; norm_num)
  have hnexp : n ^ ((1:ℝ)/4) = n ^ ((1:ℝ)/6) * n ^ ((1:ℝ)/12) := by
    rw [← Real.rpow_add (by linarith : 0 < n)]
    (congr 1; norm_num)
  rw [hdexp, hnexp]
  field_simp

/-- The parabolic term dominates linear growth in DOV L:metric-strong. -/
theorem continuum_landscape_quadratic_dominance (D K R A : ℝ) (hD : 0 < D) :
    ∃ Z : ℝ, ∀ y : ℝ, Z ≤ y →
      K * (1 + y) - (y - R)^2 / D ≤ A := by
  let Z : ℝ := max (2 * |R| + 1) (max (8 * D * (K + 1)) (8 * D * (|A| + K + 1)))
  refine ⟨Z, ?_⟩
  intro y hy
  have hR : 2 * |R| + 1 ≤ y := (le_max_left _ _).trans hy
  have hK' : 8 * D * (K + 1) ≤ y := (le_max_left _ _).trans ((le_max_right _ _).trans hy)
  have hA' : 8 * D * (|A| + K + 1) ≤ y := (le_max_right _ _).trans ((le_max_right _ _).trans hy)
  have hy0 : 0 ≤ y := by nlinarith [abs_nonneg R]
  have hdiff : y / 2 ≤ y - R := by nlinarith [le_abs_self R]
  have hsq : y^2 / 4 ≤ (y-R)^2 := by nlinarith
  have hky : 8 * D * (K + 1) * y ≤ y^2 := by nlinarith [mul_le_mul_of_nonneg_right hK' hy0]
  have hy1 : 1 ≤ y := by nlinarith [abs_nonneg R]
  have hka : 8 * D * (|A| + K + 1) ≤ y^2 := by nlinarith [sq_nonneg (y-1)]
  have hq : D * (K * (1+y) - A) ≤ (y-R)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs A) hD.le, mul_nonneg hD.le (abs_nonneg A)]
  have hq' : K * (1+y) - A ≤ (y-R)^2 / D := (le_div_iff₀ hD).2 (by nlinarith)
  linarith


-- A bounded endpoint and bounded times control the coordinate norm by the
-- distant endpoint and the common bound.
private theorem coordinate_norm_bound (p : Fin 4 → ℝ) (M y : ℝ)
    (hM : 0 ≤ M) (hy : 0 ≤ y) (h0 : |p 0| ≤ M) (h1 : |p 1| ≤ y)
    (h2 : |p 2| ≤ M) (h3 : |p 3| ≤ M) : ‖p‖ ≤ M + y := by
  apply (pi_norm_le_iff_of_nonneg (by linarith)).2
  intro i
  fin_cases i
  · change |p 0| ≤ M + y; linarith
  · change |p 1| ≤ M + y; linarith
  · change |p 2| ≤ M + y; linarith
  · change |p 3| ≤ M + y; linarith


-- The duration is at most twice the norm, while the shifted norm is at least one.
private theorem duration_norm_guard (p : Fin 4 → ℝ) :
    1 ≤ ‖p‖ + 2 ∧ p 3 - p 2 ≤ 2 * (‖p‖ + 2) := by
  have h2 : |p 2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p 2
  have h3 : |p 3| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p 3
  constructor
  · linarith [norm_nonneg p]
  · linarith [neg_abs_le (p 2), le_abs_self (p 3)]


-- On a bounded time band the logarithmic error grows at most linearly
-- in the distant endpoint.
private theorem logarithmic_linear_bound (C M D y n d : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hy : 0 ≤ y)
    (hn : 1 ≤ n) (hnup : n ≤ M + y + 2) (hd : 0 < d)
    (hdD : d ≤ D) (hdn : d ≤ 2 * n) :
    C * (d ^ ((1:ℝ)/3) * (Real.log (2*n/d)) ^ ((4:ℝ)/3) *
      (Real.log n) ^ ((2:ℝ)/3)) ≤
    (C * ((8:ℝ)^((4:ℝ)/3) * (8:ℝ)^((2:ℝ)/3) * (2:ℝ)^((1:ℝ)/6)) *
      (M+2) * D^((1:ℝ)/6)) * (1+y) := by
  have hnlin : n ^ ((1:ℝ)/4) ≤ (M+2)*(1+y) := by
    calc
      n ^ ((1:ℝ)/4) ≤ n := Real.rpow_le_self_of_one_le hn (by norm_num)
      _ ≤ M+y+2 := hnup
      _ ≤ (M+2)*(1+y) := by nlinarith [mul_nonneg hM hy]
  have hdlin : d ^ ((1:ℝ)/6) ≤ D ^ ((1:ℝ)/6) :=
    Real.rpow_le_rpow hd.le hdD (by norm_num)
  have hb := continuum_landscape_logarithmic_bound n d hn hd hdn
  have hb' := mul_le_mul_of_nonneg_left hb hC
  have hmul := mul_le_mul hnlin hdlin (Real.rpow_nonneg hd.le _) (by positivity : 0 ≤ (M+2)*(1+y))
  have hmul' := mul_le_mul_of_nonneg_left hmul
    (show 0 ≤ C * ((8:ℝ)^((4:ℝ)/3) * (8:ℝ)^((2:ℝ)/3) * (2:ℝ)^((1:ℝ)/6)) by positivity)
  calc
    _ ≤ C * ((8:ℝ)^((4:ℝ)/3) * (8:ℝ)^((2:ℝ)/3) * (2:ℝ)^((1:ℝ)/6) * n^((1:ℝ)/4) * d^((1:ℝ)/6)) := hb'
    _ ≤ _ := by nlinarith only [hmul']


-- The squared separation dominates the squared difference of the radii.
private theorem parabolic_lower_bound (s z R d D : ℝ) (hs : |s| ≤ R)
    (hz : R ≤ |z|) (hd : 0 < d) (hdD : d ≤ D) :
    (|z| - R)^2 / D ≤ (s-z)^2 / d := by
  have hD : 0 < D := lt_of_lt_of_le hd hdD
  have hdist : |z| - R ≤ |s-z| := by
    have h := abs_sub_le z s 0
    simp only [sub_zero] at h
    rw [abs_sub_comm z s] at h
    linarith
  have hsq : (|z|-R)^2 ≤ (s-z)^2 := by
    have h := sq_le_sq₀ (by linarith : 0 ≤ |z|-R) (abs_nonneg (s-z))
    simpa only [sq_abs] using h.mpr hdist
  calc
    (|z|-R)^2 / D ≤ (s-z)^2 / D := div_le_div_of_nonneg_right hsq hD.le
    _ ≤ (s-z)^2 / d := div_le_div_of_nonneg_left (sq_nonneg _) hd hdD


/-- DOV C:infty-blowup implies uniform decay across a distant seam. -/
theorem continuum_landscape_global_bound_distant_seam
    (g : C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ p : {p : Fin 4 → ℝ // p 2 < p 3},
      let d := p.val 3 - p.val 2
      let n := ‖p.val‖ + 2
      |g p + (p.val 0 - p.val 1)^2 / d| ≤
        C * d^((1:ℝ)/3) * (Real.log (2*n/d))^((4:ℝ)/3) *
          (Real.log n)^((2:ℝ)/3)) :
    ∀ R a b A : ℝ, ∃ Z : ℝ, ∀ x z t u : ℝ,
      |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
      g ⟨![x,z,t,u], htu⟩ ≤ A ∧ g ⟨![z,x,t,u], htu⟩ ≤ A := by
  intro R a b A
  -- Fix the duration and coordinate bounds on the band.
  let D := max 1 (b-a)
  let M0 := max |a| (max |b| (max R 0))
  let K := C * ((8:ℝ)^((4:ℝ)/3) * (8:ℝ)^((2:ℝ)/3) * (2:ℝ)^((1:ℝ)/6)) *
    (M0+2) * D^((1:ℝ)/6)
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hM : 0 ≤ M0 := (le_max_right R 0).trans ((le_max_right |b| _).trans (le_max_right |a| _))
  have hMR : R ≤ M0 := (le_max_left R 0).trans ((le_max_right |b| _).trans (le_max_right |a| _))
  -- Choose the threshold from quadratic dominance.
  obtain ⟨Z, hZ⟩ := continuum_landscape_quadratic_dominance D K R A hD
  refine ⟨max Z R, ?_⟩
  intro x z t u hx hz hat hub htu
  have hzR : R ≤ |z| := (le_max_right Z R).trans hz
  have hzt : Z ≤ |z| := (le_max_left Z R).trans hz
  -- Bound both time coordinates and the duration.
  have htM : |t| ≤ M0 := by
    have ha : |a| ≤ M0 := le_max_left _ _
    have hb : |b| ≤ M0 := (le_max_left |b| _).trans (le_max_right |a| _)
    apply abs_le.mpr
    constructor <;> linarith [neg_abs_le a, le_abs_self b]
  have huM : |u| ≤ M0 := by
    have ha : |a| ≤ M0 := le_max_left _ _
    have hb : |b| ≤ M0 := (le_max_left |b| _).trans (le_max_right |a| _)
    apply abs_le.mpr
    constructor <;> linarith [neg_abs_le a, le_abs_self b]
  have hd : 0 < u-t := sub_pos.mpr htu
  have hdD : u-t ≤ D := (show u-t ≤ b-a by linarith).trans (le_max_right _ _)
  -- Bound the coordinate norms in both endpoint orders.
  have hn1 : ‖(![x,z,t,u] : Fin 4 → ℝ)‖ ≤ M0 + |z| := by
    apply coordinate_norm_bound _ M0 |z| hM (abs_nonneg _) (hx.trans hMR) (le_refl _) htM huM
  have hn2 : ‖(![z,x,t,u] : Fin 4 → ℝ)‖ ≤ M0 + |z| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M0 + |z|)).2
    intro i
    fin_cases i
    · change |z| ≤ M0 + |z|; linarith
    · change |x| ≤ M0 + |z|; linarith [hx.trans hMR, abs_nonneg z]
    · change |t| ≤ M0 + |z|; linarith [abs_nonneg z]
    · change |u| ≤ M0 + |z|; linarith [abs_nonneg z]
  have hp := parabolic_lower_bound x z R (u-t) D hx hzR hd hdD
  -- Compare one ordering using the logarithmic and parabolic bounds.
  have hsingle (p : {p : Fin 4 → ℝ // p 2 < p 3})
      (hp2 : p.val 2 = t) (hp3 : p.val 3 = u)
      (hn : ‖p.val‖ ≤ M0 + |z|)
      (hpar : (|z|-R)^2 / D ≤ (p.val 0-p.val 1)^2 / (p.val 3-p.val 2)) :
      g p ≤ A := by
    have hguard := duration_norm_guard p.val
    have hlin := logarithmic_linear_bound C M0 D |z| (‖p.val‖+2) (p.val 3-p.val 2)
      hC hM (abs_nonneg z) hguard.1 (by linarith) (by rw [hp2, hp3]; exact hd)
      (by rw [hp2, hp3]; exact hdD) hguard.2
    have hg' := hg p
    dsimp only at hg'
    have hh := (abs_le.mp hg').2
    have hlin' : C * ((p.val 3-p.val 2)^((1:ℝ)/3) *
        (Real.log (2*(‖p.val‖+2)/(p.val 3-p.val 2)))^((4:ℝ)/3) *
        (Real.log (‖p.val‖+2))^((2:ℝ)/3)) ≤ K * (1+|z|) := hlin
    have hdom := hZ |z| hzt
    nlinarith only [hh, hlin', hpar, hdom]
  constructor
  · apply hsingle ⟨![x,z,t,u], htu⟩ rfl rfl hn1
    change (|z|-R)^2 / D ≤ (x-z)^2 / (u-t)
    exact hp
  · apply hsingle ⟨![z,x,t,u], htu⟩ rfl rfl hn2
    change (|z|-R)^2 / D ≤ (z-x)^2 / (u-t)
    convert hp using 1; ring


end PathLaws.DL
