/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Lp232Concave
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.AnalyticExtSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5bExtRoots

/-!
# W5b2608Mono

Kepler.Nli.Tier1Diet.W64b5b.W5b2608Mono — Zero-sqrt/zero-atan `y1`-monotonicity
bridge (`d1_pos_260`) for `#11 nliLp_2608321088x` (`y4 = 63/25`, `y3 ≤ y2`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 FoldI deltaXY boxValidB)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Tier1Diet.AnalyticExt


private theorem sq_mem_252_m {z : ℝ} (h : 2 ≤ z ∧ z ≤ 63 / 25) :
    4 ≤ z * z ∧ z * z ≤ 3969 / 625 :=
  ⟨le_trans (by norm_num) (mul_le_mul h.1 h.1 (by norm_num) (by linarith)),
   le_trans (mul_le_mul h.2 h.2 (by linarith) (by norm_num)) (by norm_num)⟩

theorem bern4_nonneg {a b t c0 c1 c2 c3 c4 p : ℝ} (ha : a ≤ t) (hb : t ≤ b) (hab : a < b)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hid : (b - a) ^ 4 * p = c0 * (b - t) ^ 4 + 4 * c1 * (t - a) * (b - t) ^ 3 +
      6 * c2 * (t - a) ^ 2 * (b - t) ^ 2 + 4 * c3 * (t - a) ^ 3 * (b - t) + c4 * (t - a) ^ 4) :
    0 ≤ p := by
  have hu : 0 ≤ t - a := by linarith
  have hv : 0 ≤ b - t := by linarith
  have hpos : 0 ≤ (b - a) ^ 4 * p := by rw [hid]; positivity
  have hba : 0 < (b - a) ^ 4 := by positivity
  exact nonneg_of_mul_nonneg_right hpos hba

private theorem sqrt_ge_quad_133_513 {t : ℝ} (hlo : 133 ≤ t) (hhi : t ≤ 513) :
    57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2 ≤ Real.sqrt t := by
  rw [Real.le_sqrt (by nlinarith only [hlo, hhi]) (by linarith)]
  have hP : 0 ≤ t - (57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2) ^ 2 := by
    by_cases h1 : t ≤ 323
    · exact bern4_nonneg hlo h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num)
        (c0 := 350972674673151 / 10 ^ 14) (c1 := 862837786119081 / 10 ^ 14)
        (c2 := 810090506444911 / 10 ^ 14) (c3 := 546336449907641 / 10 ^ 14) (c4 := 335039498274271 /
          10 ^ 14) (by ring)
    · by_cases h2 : t ≤ 418
      · exact bern4_nonneg (le_of_not_ge h1) h2 (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
          (c0 := 335039498274271 / 10 ^ 14) (c1 := 114695511228793 / 50000000000000)
          (c2 := 34214205716719 / 25000000000000) (c3 := 11296235590377 / 12500000000000) (c4 :=
            7326833435391 / 6250000000000) (by ring)
      · exact bern4_nonneg (le_of_not_ge h2) hhi (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
          (c0 := 7326833435391 / 6250000000000) (c1 := 18011098151187 / 12500000000000)
          (c2 := 61073655959959 / 25000000000000) (c3 := 222572988898763 / 50000000000000) (c4 :=
            768308115742191 / 10 ^ 14) (by ring)
  linarith

theorem arctan_taylor_bound {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x ∧ Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  have mono_ge0 : ∀ (f d : ℝ → ℝ), (∀ t, HasDerivAt f (d t) t) → (∀ t, 0 ≤ d t) → f 0 = 0 → 0 ≤ f x
    := fun f d hhd hd h0 => by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hhd
      t).continuousAt.continuousWithinAt)
      (fun t _ => (hhd t).differentiableAt.differentiableWithinAt) (fun t _ => by
        rw [(hhd t).deriv]
        exact hd t)
    linarith [hm Set.self_mem_Ici hx hx]
  have hd3 : ∀ t : ℝ, HasDerivAt (fun u => u ^ 3 / 3) (t ^ 2) t := fun t =>
    ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by norm_num)
  have hd5 : ∀ t : ℝ, HasDerivAt (fun u => u ^ 5 / 5) (t ^ 4) t := fun t =>
    ((hasDerivAt_pow 5 t).div_const 5).congr_deriv (by norm_num)
  constructor
  · have h := mono_ge0 (fun t => Real.arctan t - (t - t ^ 3 / 3)) (fun t => t ^ 4 / (1 + t ^ 2))
      (fun t => ((Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).sub (hd3 t))).congr_deriv (by
        field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring))
      (fun t => by positivity) (by simp)
    linarith
  · have h := mono_ge0 (fun t => (t - t ^ 3 / 3 + t ^ 5 / 5) - Real.arctan t) (fun t => t ^ 6 / (1 +
    t ^ 2))
      (fun t => ((((hasDerivAt_id t).sub (hd3 t)).add (hd5 t)).sub (Real.hasDerivAt_arctan
        t)).congr_deriv (by
        field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring))
      (fun t => by positivity) (by simp)
    linarith

private theorem atan_ge_96_sub {t : ℝ} (ht : t ≤ 7 / 20) :
    (24 / 25 : ℝ) * t - 6 / 1000 ≤ Real.arctan t := by
  let h : ℝ → ℝ := fun u => Real.arctan u - (24 / 25 : ℝ) * u + 6 / 1000
  have hhd : ∀ u : ℝ, HasDerivAt h (1 / (1 + u ^ 2) - 24 / 25) u := fun u =>
    (((Real.hasDerivAt_arctan u).sub ((hasDerivAt_id u).const_mul (24 / 25 : ℝ))).add_const
      _).congr_deriv (by simp [one_div])
  set s := (Real.sqrt 24)⁻¹
  have hs24_pos : (0 : ℝ) < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
  have hs_pos : 0 < s := inv_pos.mpr hs24_pos
  have hs_sq : s ^ 2 = 1 / 24 := by
    simp only [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]
    ring
  have hs24_gt : (489 / 100 : ℝ) < Real.sqrt 24 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_ub : s < 100 / 489 := by simp only [s]; rw [inv_lt_comm₀ hs24_pos (by norm_num)]; linarith
  have hneg_val : 0 ≤ h (-s) := by
    have hp5 := (arctan_taylor_bound hs_pos.le).2
    have hs3 : s ^ 3 = s / 24 := by rw [show s ^ 3 = s * s ^ 2 by ring, hs_sq]; ring
    have hs5 : s ^ 5 = s / 576 := by rw [show s ^ 5 = s * (s ^ 2) ^ 2 by ring, hs_sq]; ring
    simp only [h, Real.arctan_neg]; rw [hs3, hs5] at hp5; linarith
  have htop_val : 0 ≤ h (7 / 20) := by
    have hc := (arctan_taylor_bound (x := (7 / 20 : ℝ)) (by norm_num)).1
    simp only [h]; norm_num at hc; linarith
  have hd_sign : ∀ u : ℝ, (s ^ 2 ≤ u ^ 2 → deriv h u ≤ 0) ∧ (u ^ 2 ≤ s ^ 2 → 0 ≤ deriv h u) := fun u
    => by
    rw [(hhd u).deriv, hs_sq]
    have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
    exact ⟨fun hu => by rw [sub_nonpos, div_le_div_iff₀ hpos (by norm_num)]; linarith,
           fun hu => by rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hpos]; linarith⟩
  have hres : 0 ≤ h t := by
    by_cases h1 : t ≤ -s
    · exact le_trans hneg_val (antitoneOn_of_deriv_nonpos (convex_Iic (-s))
        (fun u _ => (hhd u).continuousAt.continuousWithinAt) (fun u _ => (hhd
          u).differentiableAt.differentiableWithinAt)
        (fun u hu => (hd_sign u).1 (by have : u ≤ -s := interior_subset hu; nlinarith only [hs_pos,
          this])) h1 Set.self_mem_Iic h1)
    · by_cases h2 : t ≤ s
      · exact le_trans hneg_val (monotoneOn_of_deriv_nonneg (convex_Icc (-s) s)
          (fun u _ => (hhd u).continuousAt.continuousWithinAt) (fun u _ => (hhd
            u).differentiableAt.differentiableWithinAt)
          (fun u hu => by rw [interior_Icc] at hu; exact (hd_sign u).2 (by nlinarith only [hs_pos,
            hu.1, hu.2]))
          ⟨le_rfl, by linarith⟩ ⟨le_of_not_ge h1, h2⟩ (le_of_not_ge h1))
      · exact le_trans htop_val (antitoneOn_of_deriv_nonpos (convex_Icc s (7 / 20))
          (fun u _ => (hhd u).continuousAt.continuousWithinAt) (fun u _ => (hhd
            u).differentiableAt.differentiableWithinAt)
          (fun u hu => by rw [interior_Icc] at hu; exact (hd_sign u).1 (by nlinarith only [hs_pos,
            hu.1, hu.2]))
          ⟨le_of_not_ge h2, ht⟩ ⟨by linarith, le_rfl⟩ ht)
  simp only [h] at hres; linarith

theorem d1_pos_260 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (h32 : y3 ≤ y2) :
    0 < dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (63 / 25) y5 y6 := by
  have hΔ_ge := deltaY_ge_133_260 h1 h2 h3 h5 h6
  have hΔ_le := deltaY_le_513_260 h1 h2 h3 h5 h6
  have hΔ_pos : 0 < deltaY y1 y2 y3 (63 / 25) y5 y6 := by linarith
  have hsD_pos : 0 < Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := Real.sqrt_pos.mpr hΔ_pos
  have hsD_ge : (1153 / 100 : ℝ) ≤ Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
    rw [Real.le_sqrt (by norm_num) hΔ_pos.le]; norm_num; linarith
  have hsD_quad := sqrt_ge_quad_133_513 hΔ_ge hΔ_le
  let qa : OxI.QR := ⟨7573, 9999⟩; let q0 : OxI.QR := ⟨3009, 999⟩
  let q1 : OxI.QR := ⟨2439, 99999⟩; let q2 : OxI.QR := ⟨1389, 99999999⟩; let qs : OxI.QR := ⟨24, 24⟩
  let Fd1 : (Fin 6 → ℝ) → ℝ := fun x =>
    let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
    let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5
    let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
    let d41 := deltaX4 x1 x2 x3 x4 x5 x6
    let d42 := deltaX4 x2 x3 x1 x5 x6 x4
    let d43 := deltaX4 x3 x1 x2 x6 x4 x5
    let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 -
      x1) * u135⁻¹)
    let g2 := (x 0 * (x 1)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
    let g3 := (x 0 * (x 2)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
    ((rho (x 0) + (qrToQ qa : ℝ)) * g1 + rho (x 1) * g2 + rho (x 2) * g3) +
      ((qrToQ q0 : ℝ) + deltaXY x * ((qrToQ q1 : ℝ) - deltaXY x * (qrToQ q2 : ℝ))) +
      (0 - d41) * (((25 / 13 : ℝ) * const1) * (qrToQ qs : ℝ)) * (x 0 * 2)⁻¹
  have hFpos := checkSimTreeExt_1_sound
    (.d1AlgQuad qa q0 q1 q2 qs) Fd1 none Shards.box_W5b_2608321088x_d1Pin
    (specExt_d1AlgQuad qa q0 q1 q2 qs Shards.box_W5b_2608321088x_d1Pin)
    [(2, 1)] Shards.tree_W5b_2608321088x_d1Pin Shards.cert_W5b_2608321088x_d1Pin
    (vec6 y1 y2 y3 (63 / 25) y5 y6)
    (fun i => by fin_cases i <;> simp only [tBox, Shards.box_W5b_2608321088x_d1Pin, vec6, qrToQ_def]
      <;>
        norm_num <;> first | exact h1 | exact h2 | exact h3 | exact h5 | exact h6)
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h32) trivial
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := (63 / 25 : ℝ) * (63 / 25); set x5 := y5 * y5; set x6 := y6 * y6
  set d41 := deltaX4 x1 x2 x3 x4 x5 x6
  have hx1 := sq_mem_252_m h1; have hx2 := sq_mem_252_m h2; have hx3 := sq_mem_252_m h3
  have hx5 := sq_mem_252_m h5; have hx6 := sq_mem_252_m h6
  have hnd41_ub : -d41 ≤ (7 / 20 : ℝ) * (2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) := by
    set u2 := x2 - 4; set u3 := x3 - 4; set u5 := x5 - 4; set u6 := x6 - 4
    have hu2 : 0 ≤ u2 ∧ u2 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hu3 : 0 ≤ u3 ∧ u3 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hu5 : 0 ≤ u5 ∧ u5 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hu6 : 0 ≤ u6 ∧ u6 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hcr : (u2 - u6) * (u3 - u5) ≤ x1 * (u2 + u3 + u5 + u6) := by
      have hsq1 : (u2 - u6) ^ 2 ≤ (1469 / 625 : ℝ) * (u2 + u6) := by nlinarith only [hu2.1, hu2.2,
        hu6.1, hu6.2]
      have hsq2 : (u3 - u5) ^ 2 ≤ (1469 / 625 : ℝ) * (u3 + u5) := by nlinarith only [hu3.1, hu3.2,
        hu5.1, hu5.2]
      nlinarith only [hsq1, hsq2, sq_nonneg ((u2 - u6) - (u3 - u5)), hx1.1, hu2.1, hu3.1, hu5.1,
        hu6.1]
    have hid : -d41 = (u2 - u6) * (u3 - u5) + x1 * (x1 + 2 * (3969 / 625) - 16 - (u2 + u3 + u5 +
      u6)) := by
      simp only [d41, deltaX4, x4, u2, u3, u5, u6]; ring
    have hx1_y1 : x1 ≤ y1 * (63 / 25) := by
      simp only [x1]; exact mul_le_mul_of_nonneg_left h1.2 (by linarith)
    nlinarith only [hid, hcr, hx1.1, hx1.2, hx1_y1, hu2.1, hu2.2, hu3.1, hu3.2, hu5.1, hu5.2, hu6.1,
      hu6.2, hsD_ge]
  set t0 := (-d41) * (2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6))⁻¹
  have hy1_pos : (0 : ℝ) < y1 := by linarith
  have hden_pos : 0 < 2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by positivity
  have hatan := atan_ge_96_sub (t := t0) (by
    simp only [t0]
    rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]
    exact hnd41_ub)
  have hdih : dihY y1 y2 y3 (63 / 25) y5 y6 = Real.pi / 2 + Real.arctan t0 := by
    have hsq : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((63 / 25) * (63 /
      25)) (y5 * y5) (y6 * y6)) =
        2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
      unfold deltaY; rw [Real.sqrt_mul (by nlinarith only [hx1.1] : (0 : ℝ) ≤ 4 * (y1 * y1)), show
        (4 : ℝ) * (y1 * y1) = (2 * y1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1_pos hΔ_pos, hsq]
  have hrho : (2699687 / 8000000 : ℝ) ≤ (25 / 13 : ℝ) * const1 := by
    have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1;
      push_cast at hm1; linarith
  have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by have hm :=
    Kepler.Nli.Engines.OxCompact.pi_bounds_real.1; push_cast at hm; linarith
  have hc_ge : (528 / 1000 : ℝ) ≤ (Real.pi / 2 - 6 / 1000) * ((25 / 13 : ℝ) * const1) := by
    nlinarith only [hpi, hrho]
  have hterm1 : (3009 / 1000 : ℝ) + deltaY y1 y2 y3 (63 / 25) y5 y6 *
      ((2439 / 100000 : ℝ) - deltaY y1 y2 y3 (63 / 25) y5 y6 * (1389 / 100000000 : ℝ)) ≤
      (Real.pi / 2 - 6 / 1000) * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5
        y6) := by
    have hA : (3009 / 1000 : ℝ) + deltaY y1 y2 y3 (63 / 25) y5 y6 *
        ((2439 / 100000 : ℝ) - deltaY y1 y2 y3 (63 / 25) y5 y6 * (1389 / 100000000 : ℝ)) ≤
        (528 / 1000 : ℝ) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
      nlinarith only [hsD_quad, hΔ_ge, hΔ_le, sq_nonneg (deltaY y1 y2 y3 (63 / 25) y5 y6)]
    linarith [mul_le_mul_of_nonneg_right hc_ge hsD_pos.le]
  have hsD_ne : Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) ≠ 0 := ne_of_gt hsD_pos
  have ht0_mul : t0 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) = (0 - d41) * (y1 * 2)⁻¹ := by
    simp only [t0]; field_simp [hsD_ne, ne_of_gt hy1_pos]; ring
  have hdih_lb : (3009 / 1000 : ℝ) + deltaY y1 y2 y3 (63 / 25) y5 y6 *
        ((2439 / 100000 : ℝ) - deltaY y1 y2 y3 (63 / 25) y5 y6 * (1389 / 100000000 : ℝ)) +
        (0 - d41) * (((25 / 13 : ℝ) * const1) * (24 / 25 : ℝ)) * (y1 * 2)⁻¹ ≤
      dihY y1 y2 y3 (63 / 25) y5 y6 * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 /
        25) y5 y6) := by
    rw [hdih]
    have hA := mul_le_mul_of_nonneg_right (by linarith : (Real.pi / 2 - 6 / 1000) + (24 / 25 : ℝ) *
      t0 ≤ Real.pi / 2 + Real.arctan t0)
      (mul_nonneg (by linarith [hrho] : 0 ≤ (25 / 13 : ℝ) * const1) hsD_pos.le)
    have hrew : ((Real.pi / 2 - 6 / 1000) + (24 / 25 : ℝ) * t0) * (((25 / 13 : ℝ) * const1) *
      Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) =
        (Real.pi / 2 - 6 / 1000) * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25)
          y5 y6) +
        (0 - d41) * (((25 / 13 : ℝ) * const1) * (24 / 25 : ℝ)) * (y1 * 2)⁻¹ := by
      rw [add_mul, show (24 / 25 : ℝ) * t0 * (((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3
        (63 / 25) y5 y6)) =
        (t0 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) * (((25 / 13 : ℝ) * const1) * (24 / 25 :
          ℝ)) by ring, ht0_mul]; ring
    linarith
  have hmul : 0 < dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (63 / 25) y5 y6 * Real.sqrt (deltaY y1 y2
    y3 (63 / 25) y5 y6) := by
    have hdd : dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (63 / 25) y5 y6 * Real.sqrt (deltaY y1 y2 y3
      (63 / 25) y5 y6) =
        dihY y1 y2 y3 (63 / 25) y5 y6 * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 /
          25) y5 y6) +
        (let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
         let d42 := deltaX4 x2 x3 x1 x5 x6 x4; let d43 := deltaX4 x3 x1 x2 x6 x4 x5
         let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 +
           x5 - x1) * u135⁻¹)
         let g2 := (y1 * y2⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
         let g3 := (y1 * y3⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
         (rho y1 + 7573 / 10000) * g1 + rho y2 * g2 + rho y3 * g3) := by
      simp only [dirtyDerivSlot, Fin.val_zero, dirtyDerivCore, x1, x2, x3, x4, x5, x6, d41]
      rw [add_mul, inv_mul_cancel_right₀ hsD_ne]
    rw [hdd]
    simp only [Fd1, vec6, deltaXY, show (qrToQ qa : ℝ) = 7573 / 10000 by norm_num [qa, qrToQ_def],
      show (qrToQ q0 : ℝ) = 3009 / 1000 by norm_num [q0, qrToQ_def],
      show (qrToQ q1 : ℝ) = 2439 / 100000 by norm_num [q1, qrToQ_def],
      show (qrToQ q2 : ℝ) = 1389 / 100000000 by norm_num [q2, qrToQ_def],
      show (qrToQ qs : ℝ) = 24 / 25 by norm_num [qs, qrToQ_def]] at hFpos
    dsimp only [x1, x2, x3, x4, x5, x6, d41, deltaY] at hdih_lb ⊢; linarith [hFpos, hdih_lb]
  exact pos_of_mul_pos_left hmul hsD_pos.le

end Kepler.Nli.Tier1Diet.W64b5b
