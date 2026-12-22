/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.Poly5Base
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Var Poly5

Kepler.Text.Local.PentHexDirect.VarPoly5

  Complete Variational Reduction on `Poly5G e0_hi d_min` (`Fin 5 → V3`):
  1. Move 1 (`norm_eq_two_of_both_edges_gt_two`): radial scaling `v k ↦ (1 - t) • v k`.
  2. Move 2 (`flat_vertex_edges_eq_or_gt`): great-circle slide of a flat vertex (`poly5Angle v k =
  π`).
  3. Move 3 (`rodrigues_shrink_edge_eq_two`): 1-vertex Rodrigues rotation `rodrigues (v (k+4)) θ (v
  k)`.
  4. Master Dichotomy (`poly5G_lexMin_dichotomy` & `poly5_lexMin_dichotomy`).

  Zero `sorry`, zero `native_decide`, zero `LocalAuto*` imports.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open scoped BigOperators
open Kepler.Geom Kepler.Text


/-! ## 1. Arithmetic, Monotonicity Hypothesis & Angle Helpers on `Fin 5` -/

private lemma f5_41 (k : Fin 5) : k + 4 + 1 = k := by fin_cases k <;> decide
private lemma f5_42 (k : Fin 5) : k + 4 + 2 = k + 1 := by fin_cases k <;> decide
private lemma f5_11 (k : Fin 5) : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
private lemma f5_12 (k : Fin 5) : k + 1 + 2 = k + 3 := by fin_cases k <;> decide
private lemma f5_14 (k : Fin 5) : k + 1 + 4 = k := by fin_cases k <;> decide
private lemma f5_43 (k : Fin 5) : k + 4 + 3 = k + 2 := by fin_cases k <;> decide
private lemma f5_44 (k : Fin 5) : k + 4 + 4 = k + 3 := by fin_cases k <;> decide
private lemma f5_13 (k : Fin 5) : k + 1 + 3 = k + 4 := by fin_cases k <;> decide
private lemma f5_1_ne_4 (k : Fin 5) : k + 1 ≠ k + 4 := by fin_cases k <;> decide
private lemma f5_succ_ne (i k : Fin 5) (h4 : i ≠ k + 4) : i + 1 ≠ k := fun h => h4 (by rw [← h,
  f5_14])
private lemma f5_cyc_rot (a b c : Fin 5) (h : IsCyclic5 a b c) : IsCyclic5 b c a := by
  revert h
  unfold IsCyclic5
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private lemma f5_cyc_ne (a b c : Fin 5) (h : IsCyclic5 a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  revert h
  unfold IsCyclic5
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private lemma f5_cyc_k_cases (k p q : Fin 5) (h : IsCyclic5 k p q) :
    (p = k + 1 ∧ q = k + 4) ∨ (p = k + 2 ∧ q = k + 4) ∨ (p = k + 3 ∧ q = k + 4) ∨
    (p = k + 1 ∧ q = k + 2) ∨ (p = k + 1 ∧ q = k + 3) ∨ (p = k + 2 ∧ q = k + 3) := by
  revert h
  unfold IsCyclic5
  fin_cases k <;> fin_cases p <;> fin_cases q <;> decide
private lemma f5_cyc_adj1 (k p q : Fin 5) (h : IsCyclic5 k p q) : (k + 1 = p ∨ k + 1 = q) ∨
  IsCyclic5 (k + 1) p q := by revert h; unfold IsCyclic5; fin_cases k <;> fin_cases p <;> fin_cases
  q <;> decide
private lemma f5_cyc_adj4 (k p q : Fin 5) (h : IsCyclic5 k p q) : (k + 4 = p ∨ k + 4 = q) ∨
  IsCyclic5 (k + 4) p q := by revert h; unfold IsCyclic5; fin_cases k <;> fin_cases p <;> fin_cases
  q <;> decide
private lemma f5_exhaustive (i j : Fin 5) :
    i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3 ∨ i = j + 4 := by
  fin_cases i <;> fin_cases j <;> decide

/-- `y5`-monotonicity hypothesis on `taum` for edge-shrinking `y5' < y5` on prolonged triangles. -/
def TaumMonoY5 : Prop :=
  ∀ y1 y2 y3 y4 y5 y5' y6 : ℝ,
    2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
    3.01 ≤ y4 → 2 ≤ y5' → y5' < y5 → y5 ≤ 3.01 → 2 ≤ y6 → y6 ≤ 3.01 →
    (y5 ≤ 2.52 ∨ y6 ≤ 2.52) →
    0 ≤ deltaY y1 y2 y3 y4 y5' y6 → 0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
    taum y1 y2 y3 y4 y5' y6 < taum y1 y2 y3 y4 y5 y6

/-- Exact value `dihY 2 2 2 2 2 2 = Real.arccos (1 / 3)`. -/
lemma dihY_regular_eq_arccos : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
  unfold dihY dihXf
  rw [show deltaX (2*2) (2*2) (2*2) (2*2) (2*2) (2*2) = 128 by unfold deltaX; norm_num,
      show deltaX4 (2*2) (2*2) (2*2) (2*2) (2*2) (2*2) = 16 by unfold deltaX4; norm_num]
  have hsq : Real.sqrt (4 * (2 * 2) * 128) ^ 2 + 16 ^ 2 = 48 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [pi_div_two_add_atn2_eq_arccos (Real.sqrt_nonneg _) (by linarith), hsq,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 48)]
  congr 1; norm_num

/-- Pure Mathlib bounds `0 < sol0V` and `sol0V < 0.58`. -/
lemma sol0V_bounds : 0 < sol0V ∧ sol0V < 0.58 := by
  have hsol : sol0V = 3 * Real.arccos (1 / 3) - Real.pi := by
    unfold sol0V solY
    rw [dihY_regular_eq_arccos]
    ring
  rw [hsol]
  have hpi1 := Real.pi_gt_d4; have hpi2 := Real.pi_lt_d4
  refine ⟨?_, ?_⟩
  · have h1 : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith
        [Real.pi_pos])]
    linarith [Real.arccos_lt_arccos (by norm_num : (-1 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1
      / 2) (by norm_num)]
  · have hcos_lt : Real.cos 1.24 < 1 / 3 := by
      rw [← Real.sin_pi_div_two_sub 1.24]
      linarith [Real.sin_le (show (0 : ℝ) ≤ Real.pi / 2 - 1.24 by linarith)]
    have hlt := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos_lt (by norm_num)
    rw [Real.arccos_cos (by norm_num) (by linarith)] at hlt; linarith

lemma const1_pos : 0 < const1 := div_pos sol0V_bounds.1 Real.pi_pos

lemma rhoV_ge_one {y : ℝ} (hy : 2 ≤ y) : 1 ≤ rhoV y := by
  unfold rhoV
  have h : 0 ≤ const1 * (y - 2) / (2.52 - 2) :=
    div_nonneg (mul_nonneg const1_pos.le (by linarith)) (by norm_num)
  linarith

lemma rhoV_strictMono {y₁ y₂ : ℝ} (h : y₁ < y₂) : rhoV y₁ < rhoV y₂ := by
  unfold rhoV
  have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith : y₁ - 2 < y₂ - 2)
    const1_pos)
    (by norm_num : (0 : ℝ) < 2.52 - 2)
  linarith

private lemma quad_concave_ge {a b c lo hi t C : ℝ} (ha : a ≤ 0) (ht : lo ≤ t ∧ t ≤ hi)
    (hlo : C ≤ a * lo ^ 2 + b * lo + c) (hhi : C ≤ a * hi ^ 2 + b * hi + c) :
    C ≤ a * t ^ 2 + b * t + c := by
  rcases eq_or_lt_of_le (le_trans ht.1 ht.2) with h_eq | hlt
  · rw [show t = lo by linarith]; exact hlo
  · have hid : (hi - t) * (a * lo ^ 2 + b * lo + c) + (t - lo) * (a * hi ^ 2 + b * hi + c) -
        (hi - lo) * (a * t ^ 2 + b * t + c) = a * (hi - t) * (t - lo) * (hi - lo) := by ring
    have h1 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr ht.1)
    nlinarith [sub_pos.mpr hlt, mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ha
      (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr ht.1)) (sub_nonneg.mpr (le_trans ht.1 ht.2))]

private lemma upsX_ge_48_of_box301 {y1 y2 y6 : ℝ} (h1a : 2 ≤ y1) (h1b : y1 ≤ 2.52) (h2a : 2 ≤ y2)
  (h2b : y2 ≤ 2.52)
    (h6a : 2 ≤ y6) (h6b : y6 ≤ 3.01) : 48 ≤ upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x6 := y6 * y6
  have hx1 : 4 ≤ x1 ∧ x1 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hsym : ∀ a b c : ℝ, upsX a b c = upsX a c b := fun a b c => by unfold upsX; ring
  have peel : ∀ a b t lo hi : ℝ, lo ≤ t ∧ t ≤ hi → 48 ≤ upsX a b lo → 48 ≤ upsX a b hi → 48 ≤ upsX a
    b t := fun a b t lo hi ht hA hB => by
    have heq : ∀ s, upsX a b s = (-1) * s ^ 2 + (2 * a + 2 * b) * s + (2 * a * b - a ^ 2 - b ^ 2) :=
      fun s => by unfold upsX; ring
    rw [heq]; exact quad_concave_ge (by norm_num) ht (by rw [← heq]; exact hA) (by rw [← heq]; exact
      hB)
  have peel1 : ∀ t s : ℝ, (t = 4 ∨ t = 6.3504) → (s = 4 ∨ s = 9.0601) → 48 ≤ upsX x1 t s := fun t s
    ht hs => by
    have heq : ∀ a, upsX a t s = (-1) * a ^ 2 + (2 * t + 2 * s) * a + (2 * t * s - t ^ 2 - s ^ 2) :=
      fun a => by unfold upsX; ring
    rw [heq]; refine quad_concave_ge (by norm_num) hx1 ?_ ?_ <;> rcases ht with rfl | rfl <;> rcases
      hs with rfl | rfl <;> rw [← heq] <;> unfold upsX <;> norm_num
  refine peel x1 x2 x6 4 9.0601 ⟨by nlinarith, by nlinarith⟩
    (by rw [hsym x1 x2 4]; exact peel x1 4 x2 4 6.3504 ⟨by nlinarith, by nlinarith⟩ (peel1 4 4 (.inl
      rfl) (.inl rfl)) (by rw [hsym x1 4 6.3504]; exact peel1 6.3504 4 (.inr rfl) (.inl rfl)))
    (by
      rw [hsym x1 x2 9.0601]; exact peel x1 9.0601 x2 4 6.3504 ⟨by nlinarith, by nlinarith⟩
        (by rw [hsym x1 9.0601 4]; exact peel1 4 9.0601 (.inl rfl) (.inr rfl))
        (by rw [hsym x1 9.0601 6.3504]; exact peel1 6.3504 9.0601 (.inr rfl) (.inr rfl)))

private lemma deltaX4_le_25_of_diag_ge_301_pro {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1a : 2 ≤ y1) (h1b : y1 ≤ 2.52) (h2a : 2 ≤ y2) (h2b : y2 ≤ 2.52) (h3a : 2 ≤ y3) (h3b : y3 ≤
      2.52)
    (h4 : 3.01 ≤ y4) (h5a : 2 ≤ y5) (h5b : y5 ≤ 3.01) (h6a : 2 ≤ y6) (h6b : y6 ≤ 3.01) (h_adj : y5 ≤
      2.52 ∨ y6 ≤ 2.52) :
    deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) ≤ 25 := by
  have base : ∀ {a b c d e f : ℝ}, 2 ≤ a → a ≤ 2.52 → 2 ≤ b → b ≤ 2.52 → 2 ≤ c → c ≤ 2.52 → 3.01 ≤ d
    → 2 ≤ e → e ≤ 3.01 → 2 ≤ f → f ≤ 2.52 →
      deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) ≤ 25 := by
    intro a b c d e f ha ha' hb hb' hc hc' hd he he' hf hf'; unfold deltaX4
    set x1 := a*a; set x2 := b*b; set x3 := c*c; set x4 := d*d; set x5 := e*e; set x6 := f*f
    have hx1 : (4 : ℝ) ≤ x1 ∧ x1 ≤ 6.3504 := ⟨by nlinarith only [ha], by nlinarith only [ha, ha']⟩
    have hx2 : (4 : ℝ) ≤ x2 ∧ x2 ≤ 6.3504 := ⟨by nlinarith only [hb], by nlinarith only [hb, hb']⟩
    have hx3 : (4 : ℝ) ≤ x3 ∧ x3 ≤ 6.3504 := ⟨by nlinarith only [hc], by nlinarith only [hc, hc']⟩
    have hx4a : (9.0601 : ℝ) ≤ x4 := by nlinarith only [hd]
    have hx5b : x5 ≤ 9.0601 := by nlinarith only [he, he']
    have hx6 : (4 : ℝ) ≤ x6 ∧ x6 ≤ 6.3504 := ⟨by nlinarith only [hf], by nlinarith only [hf, hf']⟩
    have h1 : -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 - x4 + x5 + x6)
      ≤
        -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 - 18.1202 + x5 + x6) := by
          nlinarith only [hx1.1, hx4a]
    have h2 : x2 * x5 + x3 * x6 - x5 * x6 + x1 * (x5 + x6) ≤ x2 * 9.0601 + x3 * x6 - 9.0601 * x6 +
      x1 * (9.0601 + x6) := by
      nlinarith only [mul_nonneg (by linarith [hx1.1, hx2.1, hx6.2] : 0 ≤ x1 + x2 - x6) (by linarith
        : 0 ≤ 9.0601 - x5)]
    have h3 : -x2 * x3 + (x1 + 9.0601) * x2 ≤ -6.3504 * x3 + (x1 + 9.0601) * 6.3504 := by
      nlinarith only [mul_nonneg (by linarith [hx1.1, hx3.2] : 0 ≤ x1 + 9.0601 - x3) (by linarith
        [hx2.2] : 0 ≤ 6.3504 - x2)]
    by_cases hcmp : x1 + x3 ≤ 9.0601
    · nlinarith only [h1, h2, h3, mul_nonpos_of_nonpos_of_nonneg (by linarith : x1 + x3 - 9.0601 ≤
      0) (by linarith [hx6.1] : 0 ≤ x6 - 4),
        mul_nonneg (by linarith [hx1.1] : 0 ≤ x1 - 4) (by linarith [hx1.2] : 0 ≤ 6.3504 - x1),
          hx1.1, hx1.2, hx3.1, hx3.2, hx6.1, hx6.2]
    · nlinarith only [h1, h2, h3, mul_nonneg (by linarith : 0 ≤ x1 + x3 - 9.0601) (by linarith
      [hx6.2] : 0 ≤ 6.3504 - x6),
        mul_nonneg (by linarith [hx1.1] : 0 ≤ x1) (by linarith [hx3.2] : 0 ≤ 6.3504 - x3), sq_nonneg
          (x1 - 5), hx1.1, hx1.2, hx3.1, hx3.2, hx6.1, hx6.2]
  rcases h_adj with h5 | h6
  · rw [← deltaX4_sym]; exact base h1a h1b h3a h3b h2a h2b h4 h6a h6b h5a h5
  · exact base h1a h1b h2a h2b h3a h3b h4 h5a h5b h6a h6

private theorem dihY_pos_of_diag_ge_301_pro {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1a : 2 ≤ y1) (h1b : y1 ≤ 2.52) (h2a : 2 ≤ y2) (h2b : y2 ≤ 2.52)
    (h3a : 2 ≤ y3) (h3b : y3 ≤ 2.52) (h4 : 3.01 ≤ y4)
    (h5a : 2 ≤ y5) (h5b : y5 ≤ 3.01) (h6a : 2 ≤ y6) (h6b : y6 ≤ 3.01)
    (h_adj : y5 ≤ 2.52 ∨ y6 ≤ 2.52) (_hdel : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) : 0 < dihY y1 y2 y3 y4 y5
      y6 := by
  unfold dihY dihXf
  set x1 := y1*y1; set x2 := y2*y2; set x3 := y3*y3; set x4 := y4*y4; set x5 := y5*y5; set x6 :=
    y6*y6
  by_cases hd4n : deltaX4 x1 x2 x3 x4 x5 x6 < 0
  · have hat := atn2_pos_of_y_pos (Real.sqrt_nonneg (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (neg_pos.mpr hd4n)
    linarith [Real.pi_pos]
  · push Not at hd4n
    have hd4_le := deltaX4_le_25_of_diag_ge_301_pro h1a h1b h2a h2b h3a h3b h4 h5a h5b h6a h6b h_adj
    have h4Δ : 1679 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
      nlinarith only [hd4n, hd4_le, upsX_ge_48_of_box301 h1a h1b h2a h2b h6a h6b,
        upsX_ge_48_of_box301 h1a h1b h3a h3b h5a h5b,
        four_x1_deltaX_add_deltaX4_sq x1 x2 x3 x4 x5 x6]
    have hsq_gt : 25 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
      Real.lt_sqrt_of_sq_lt (by linarith only [h4Δ])
    have habs : |-deltaX4 x1 x2 x3 x4 x5 x6| < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
      rw [abs_neg, abs_of_nonneg hd4n]; linarith
    unfold atn2; simp only [habs, ↓reduceIte]
    have harg : -1 < -deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
      (lt_div_iff₀ (by linarith)).mpr (by linarith)
    linarith [Real.pi_pos, Real.arctan_one, Real.arctan_neg (1 : ℝ), Real.arctan_lt_arctan_iff.mpr
      harg]

private lemma poly5G_adj_edges_pro {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (k : Fin 5) :
    (dist (v k) (v (k + 1)) ≤ 3.01 ∧ dist (v (k + 4)) (v k) ≤ 2.52) ∨
    (dist (v (k + 4)) (v k) ≤ 3.01 ∧ dist (v k) (v (k + 1)) ≤ 2.52) := by
  have he1 := le_trans (hv.2.1 k).2 (edgeHi5_le he_hi k)
  have he4 := le_trans (hv.2.1 (k + 4)).2 (edgeHi5_le he_hi (k + 4)); rw [f5_41] at he4
  by_cases hk0 : k = 0
  · subst hk0; left; refine ⟨he1, ?_⟩
    have h := (hv.2.1 4).2; unfold edgeHi5 at h; simpa [f5_41] using h
  · right; refine ⟨he4, ?_⟩
    have h := (hv.2.1 k).2; unfold edgeHi5 at h; simpa [hk0] using h

lemma exists_angle_lt_pi {e0_hi d_min : ℝ} (_he : e0_hi ≤ 3.01) (_hd : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5G e0_hi d_min) (htau : tau5 v < 1.40) :
    ∃ i : Fin 5, poly5Angle v i < Real.pi := by
  by_contra hall; push Not at hall
  have hpi_all : ∀ i : Fin 5, poly5Angle v i = Real.pi := fun i => le_antisymm (hv.2.2.2.2 i) (hall
    i)
  have hsum : 5 * Real.pi ≤ ∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i := by
    calc (5 : ℝ) * Real.pi = ∑ _i : Fin 5, Real.pi := by simp
      _ ≤ ∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i := Finset.sum_le_sum fun i _ => by
          rw [hpi_all i]; nlinarith [rhoV_ge_one (hv.1 i).1, Real.pi_pos]
  unfold tau5 at htau; have hpi := Real.pi_gt_three; have hsol := sol0V_bounds.2; linarith

/-! ## 2. Move 1 — Radial Scaling (`norm_eq_two_of_both_edges_gt_two`) & Shared Update Helpers -/

lemma eventually_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (hd : 0 < d) :
    ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), f 0 < f t := by
  have hlim : Filter.Tendsto (fun t => (f t - f 0) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    simpa [hasDerivAt_iff_tendsto_slope, slope_def_field, div_eq_inv_mul] using
      hf.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx))
  filter_upwards [hlim (lt_mem_nhds hd), self_mem_nhdsWithin] with t hpos ht
  rw [Set.mem_Ioi] at ht; nlinarith [(lt_div_iff₀ ht).mp hpos]

lemma eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (hd : d < 0) :
    ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), f t < f 0 := by
  have h := eventually_gt_of_hasDerivAt_pos hf.neg (neg_pos.mpr hd)
  filter_upwards [h] with t ht; dsimp only [Pi.neg_apply] at ht; linarith

lemma exists_pos_of_eventually_nhdsWithin {P : ℝ → Prop}
    (h : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), P t) : ∃ t : ℝ, 0 < t ∧ P t := by
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  have hpos : 0 < r / 2 := by linarith
  refine ⟨r / 2, hpos, hP ?_ hpos⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  linarith

private lemma eventually_gt_cont {f : ℝ → ℝ} {c : ℝ} (hc : Continuous f) (h0 : c < f 0) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), c < f t :=
  (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds

private lemma eventually_lt_cont {f : ℝ → ℝ} {c : ℝ} (hc : Continuous f) (h0 : f 0 < c) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f t < c :=
  (hc.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds

private lemma update_det3_nonneg5 {v : Fin 5 → V3}
    (hv_det : ∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (v a) (v b) (v c))
    (k : Fin 5) (x : V3)
    (hx_det : ∀ p q : Fin 5, IsCyclic5 k p q → 0 ≤ det3 x (v p) (v q))
    (a b c : Fin 5) (hcyc : IsCyclic5 a b c) :
    0 ≤ det3 (Function.update v k x a) (Function.update v k x b) (Function.update v k x c) := by
  have hd := f5_cyc_ne a b c hcyc
  rcases (by omega : a = k ∨ b = k ∨ c = k ∨ (a ≠ k ∧ b ≠ k ∧ c ≠ k)) with rfl | rfl | rfl | ⟨ha,
    hb, hc⟩
  · simp only [Function.update_self, Function.update_of_ne hd.1.symm, Function.update_of_ne hd.2.2];
    exact hx_det b c hcyc
  · simp only [Function.update_self, Function.update_of_ne hd.1, Function.update_of_ne hd.2.1.symm];
    rw [det3_cyclic]; exact hx_det c a (f5_cyc_rot _ _ _ hcyc)
  · simp only [Function.update_self, Function.update_of_ne hd.2.2.symm, Function.update_of_ne
    hd.2.1]; rw [det3_cyclic, det3_cyclic]; exact hx_det a b (f5_cyc_rot _ _ _ (f5_cyc_rot _ _ _
    hcyc))
  · simp only [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc]; exact
    hv_det a b c hcyc

private lemma poly5G_update_mem {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min) (hd_hi
  : d_min ≤ 3.01)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (k : Fin 5) (x : V3)
    (hnorm_x : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2.52) (hedge_k : 2 ≤ dist x (v (k + 1)) ∧ dist x (v (k + 1)) ≤
      edgeHi5 e0_hi k)
    (hedge_4 : 2 ≤ dist (v (k + 4)) x ∧ dist (v (k + 4)) x ≤ edgeHi5 e0_hi (k + 4))
    (hdiag_x : ∀ i : Fin 5, 3.01 < dist (Function.update v k x i) (Function.update v k x (i + 2)))
    (hdet_x : ∀ p q : Fin 5, IsCyclic5 k p q → 0 ≤ det3 x (v p) (v q))
    (hang_x : ∀ i : Fin 5, poly5Angle (Function.update v k x) i < 2 * Real.pi) : Function.update v k
      x ∈ Poly5G e0_hi d_min := by
  let w := Function.update v k x
  have hnorm' : ∀ i : Fin 5, 2 ≤ ‖w i‖ ∧ ‖w i‖ ≤ 2.52 := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [w] using hnorm_x
    · simp only [w, Function.update_of_ne hi]; exact hv.1 i
  have hedge' : ∀ i : Fin 5, 2 ≤ dist (w i) (w (i + 1)) ∧ dist (w i) (w (i + 1)) ≤ edgeHi5 e0_hi i
    := fun i => by
    by_cases hi1 : i = k
    · subst hi1; simpa [w, Function.update_of_ne (fin5_ne_add i (by decide : (1 : Fin 5) ≠ 0)).symm]
      using hedge_k
    · by_cases hi4 : i = k + 4
      · subst hi4; simpa [w, f5_41, Function.update_of_ne (fin5_ne_add k (by decide : (4 : Fin 5) ≠
        0)).symm] using hedge_4
      · simp only [w, Function.update_of_ne hi1, Function.update_of_ne (f5_succ_ne i k hi4)]; exact
        hv.2.1 i
  have hdet' := update_det3_nonneg5 hv.2.2.2.1 k x hdet_x
  refine ⟨hnorm', hedge', fun i => le_trans hd_hi (hdiag_x i).le, hdet', fun i => ?_⟩
  have h1 := fun {a b : Fin 5} (hab : a ≠ b) => cross3_pos_of_bounds_G he_hi hd_lo hnorm' hedge'
    (fun j => le_trans hd_hi (hdiag_x j).le) hab
  exact angle_sum3_le_pi_of_lt_two_pi (by linarith [(hnorm' i).1]) (h1 (fin5_ne_add i (by decide :
    (1 : Fin 5) ≠ 0)))
    (h1 (fin5_ne_add i (by decide : (2 : Fin 5) ≠ 0))) (h1 (fin5_ne_add i (by decide : (3 : Fin 5) ≠
      0))) (h1 (fin5_ne_add i (by decide : (4 : Fin 5) ≠ 0)))
    (hdet' _ _ _ (isCyclic5_shift i 1 2 (by decide))) (hdet' _ _ _ (isCyclic5_shift i 2 3 (by
      decide))) (hdet' _ _ _ (isCyclic5_shift i 3 4 (by decide))) (hdet' _ _ _ (isCyclic5_shift i 1
      4 (by decide))) (hang_x i)

private lemma eventually_update_diag_ang5 {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤
  d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i +
      2))) {v' : ℝ → Fin 5 → V3} (hv'_cont : Continuous v') (hv'0 : v' 0 = v) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (∀ i : Fin 5, 3.01 < dist (v' t i) (v' t (i + 2))) ∧ (∀
      i : Fin 5, poly5Angle (v' t) i < 2 * Real.pi) :=
  (Filter.eventually_all.mpr fun i => eventually_gt_cont (((continuous_apply i).comp hv'_cont).dist
    ((continuous_apply (i + 2)).comp hv'_cont)) (by
    dsimp only [Function.comp_apply]
    rw [hv'0]
    exact hdiag i)).and
    (Filter.eventually_all.mpr fun i => ((hv'0 ▸ continuousAt_poly5Angle_G he_hi hd_lo hv i).comp
      (hv'_cont.continuousAt (x := (0 : ℝ))) |>.eventually
      (gt_mem_nhds (by change poly5Angle (v' 0) i < 2 * Real.pi; rw [hv'0]; linarith [hv.2.2.2.2 i,
        Real.pi_pos]))).filter_mono nhdsWithin_le_nhds)

private lemma norm_sub_smul_eq_zero_of_dot3 {a b : V3} {r : ℝ}
    (hdot : dot3 a b = r * ‖b‖ ^ 2) (hnorm : ‖a‖ ^ 2 = r ^ 2 * ‖b‖ ^ 2) :
    a = r • b := by
  have hsq : ‖a - r • b‖ ^ 2 = 0 := by
    rw [← dot3_self, dot3_sub_left, dot3_sub_right, dot3_sub_right, dot3_smul_left, dot3_smul_left,
        dot3_smul_right, dot3_smul_right, dot3_self, dot3_self, dot3_comm b a, hdot, hnorm]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma flat_tauTri_eq {x a b : V3} {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hx : x = r1 • a + r2 • b) (hab : 0 < ‖cross3 a b‖) (hxa : 0 < ‖cross3 x a‖) (hxb : 0 < ‖cross3
      x b‖) :
    tauTri x a b = rhoV ‖x‖ * Real.pi - (Real.pi + sol0V) := by
  have cross3_add_r : ∀ u v w : V3, cross3 u (v + w) = cross3 u v + cross3 u w := fun u v w => by
    ext i; fin_cases i <;> simp [cross3_zero_apply, cross3_one_apply, cross3_two_apply] <;> ring
  have hax : cross3 a x = r2 • cross3 a b := by rw [hx, cross3_add_r, cross3_smul_right,
    cross3_smul_right, cross3_self, smul_zero, zero_add]
  have hbx : cross3 b x = r1 • cross3 b a := by rw [hx, cross3_add_r, cross3_smul_right,
    cross3_smul_right, cross3_self, smul_zero, add_zero]
  have h1 : dihTri x a b = Real.pi := by
    rw [dihTri_eq_arccos hxa hxb, show cross3 x a = (-r2) • cross3 a b by rw [cross3_anticomm, hax,
      neg_smul],
      show cross3 x b = r1 • cross3 a b by rw [cross3_anticomm, hbx, cross3_anticomm a b, smul_neg,
        neg_neg]]
    simp only [dot3_smul_left, dot3_smul_right, dot3_self, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hr1, abs_of_pos hr2]
    rw [← Real.arccos_neg_one]; congr 1; field_simp [hr1.ne', hr2.ne', hab.ne']
  have h2 : dihTri a b x = 0 := by
    rw [dihTri_eq_arccos hab (by rwa [cross3_anticomm, norm_neg]), hax]
    simp only [dot3_smul_right, dot3_self, norm_smul, Real.norm_eq_abs, abs_of_pos hr2]; rw [←
      Real.arccos_one]; congr 1; field_simp [hr2.ne', hab.ne']
  have h3 : dihTri b x a = 0 := by
    have hba : 0 < ‖cross3 b a‖ := by rwa [cross3_anticomm, norm_neg]
    rw [dihTri_eq_arccos (by rwa [cross3_anticomm, norm_neg]) hba, hbx]
    simp only [dot3_smul_left, dot3_self, norm_smul, Real.norm_eq_abs, abs_of_pos hr1]; rw [←
      Real.arccos_one]; congr 1; field_simp [hr1.ne', hba.ne']
  rw [tauTri_eq_rho_sum, h1, h2, h3]; ring

private lemma cross3_collinear_of_det3_zero5 {a b c : V3} (hab : 0 < ‖cross3 a b‖) (hbc : 0 <
  ‖cross3 b c‖) (hzero : det3 a b c = 0) :
    ∃ μ : ℝ, μ ≠ 0 ∧ cross3 b c = μ • cross3 a b := by
  have hcc0 : cross3 (cross3 a b) (cross3 b c) = 0 := by
    have hc : dot3 (cross3 a b) c = 0 := by
      rw [dot3_comm]
      change det3 c a b = 0
      rw [det3_cyclic]
      exact hzero
    have hb : dot3 (cross3 a b) b = 0 := by
      rw [dot3_comm]
      exact dot3_cross3_right _ _
    rw [cross3_cross3, hc, hb]
    simp
  have hsq : dot3 (cross3 a b) (cross3 b c) ^ 2 = ‖cross3 a b‖ ^ 2 * ‖cross3 b c‖ ^ 2 := by
    have hlag := dot3_cross3_cross3 (cross3 a b) (cross3 b c) (cross3 a b) (cross3 b c)
    rw [hcc0, dot3_self, norm_zero, zero_pow (by norm_num), dot3_self, dot3_self, dot3_comm (cross3
      b c)] at hlag; linarith
  set μ := dot3 (cross3 a b) (cross3 b c) / ‖cross3 a b‖ ^ 2
  have hμ_ne : μ ≠ 0 := fun h0 => by
    rw [(div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hab.ne'),
      zero_pow (by norm_num)] at hsq
    linarith [show 0 < ‖cross3 a b‖ ^ 2 * ‖cross3 b c‖ ^ 2 by positivity]
  exact ⟨μ, hμ_ne, norm_sub_smul_eq_zero_of_dot3 (by
      rw [dot3_comm]
      dsimp only [μ]
      field_simp [hab.ne'])
    (by dsimp only [μ]; field_simp [hab.ne']; nlinarith [hsq])⟩

private lemma poly5G_ear_angle_pos {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i +
      2))) (k : Fin 5) : 0 < poly5Angle v k := by
  rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k]; unfold dihTri
  have h301 : 3.01 ≤ dist (v (k + 1)) (v (k + 4)) := by have h := (hdiag (k + 4)).le; rwa [f5_42,
    dist_comm] at h
  have he4 : 2 ≤ dist (v k) (v (k + 4)) := by have h := (hv.2.1 (k + 4)).1; rwa [f5_41, dist_comm]
    at h
  have hdel : 0 ≤ deltaY ‖v k‖ ‖v (k + 1)‖ ‖v (k + 4)‖ (dist (v (k + 1)) (v (k + 4))) (dist (v k) (v
    (k + 4))) (dist (v k) (v (k + 1))) := by
    unfold deltaY; have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm; simp only [hsq, ←
      four_det3_sq_eq_deltaX]; positivity
  rcases poly5G_adj_edges_pro he_hi hv k with ⟨h1u, h4u⟩ | ⟨h4u, h1u⟩
  · exact dihY_pos_of_diag_ge_301_pro (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2 (hv.1
    (k + 4)).1 (hv.1 (k + 4)).2
      h301 he4 (by rw [dist_comm]; linarith) (hv.2.1 k).1 h1u (Or.inl (by rw [dist_comm]; exact
        h4u)) hdel
  · exact dihY_pos_of_diag_ge_301_pro (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2 (hv.1
    (k + 4)).1 (hv.1 (k + 4)).2
      h301 he4 (by rw [dist_comm]; exact h4u) (hv.2.1 k).1 (le_trans h1u (by norm_num)) (Or.inr h1u)
        hdel

/-- **Move 1 (Radial Scaling)**:
If `v` minimizes `tau5` on `Poly5G e0_hi d_min`, all diagonals are `> 3.01`, and both edges
incident to `v k` are strictly greater than `2`, then **`‖v k‖ = 2`**! -/
theorem norm_eq_two_of_both_edges_gt_two {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hmin : ∀ w ∈ Poly5G e0_hi d_min, tau5 v ≤ tau5 w)
    (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)))
    (k : Fin 5)
    (he_next : 2 < dist (v k) (v (k + 1)))
    (he_prev : 2 < dist (v (k + 4)) (v k)) :
    ‖v k‖ = 2 := by
  by_contra hne
  have hk_gt2 : 2 < ‖v k‖ := lt_of_le_of_ne (hv.1 k).1 (Ne.symm hne)
  let v' : ℝ → Fin 5 → V3 := fun t => Function.update v k ((1 - t) • v k)
  have hv'_cont : Continuous v' := continuous_pi fun i => by
    by_cases hi : i = k; · subst hi; simp only [v', Function.update_self]; exact
      (continuous_const.sub continuous_id).smul continuous_const
    · simp only [v', Function.update_of_ne hi]; exact continuous_const
  have hv'0 : v' 0 = v := by ext i; by_cases hi : i = k <;> simp [v', hi]
  have hev_edge : ∀ w : V3, ‖w‖ ≤ 2.52 → 2 < dist (v k) w →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist ((1 - t) • v k) w ∧ dist ((1 - t) • v k) w ≤
        dist (v k) w := fun w _ hgt => by
    have hsq_eq : ∀ t : ℝ, dist ((1 - t) • v k) w ^ 2 = (1 - t) ^ 2 * ‖v k‖ ^ 2 - 2 * (1 - t) * dot3
      (v k) w + ‖w‖ ^ 2 := fun t => by
      rw [dist_sq_eq_dot3, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, dot3_smul_left]; ring
    have hd_deriv : HasDerivAt (fun t : ℝ => dist ((1 - t) • v k) w ^ 2) (-2 * (‖v k‖ ^ 2 - dot3 (v
      k) w)) 0 := by
      simp_rw [hsq_eq]
      refine ((((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).pow 2 |>.mul_const (‖v k‖ ^
        2)).sub
        ((((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).const_mul 2).mul_const (dot3 (v k)
          w)) |>.add_const (‖w‖ ^ 2)).congr_deriv (by norm_num; ring)
    have hdot_pos : 0 < ‖v k‖ ^ 2 - dot3 (v k) w := by
      have := dist_sq_eq_dot3 (v k) w
      nlinarith [(hv.1 k).1, norm_nonneg w]
    refine (eventually_gt_cont (((continuous_const.sub continuous_id).smul continuous_const).dist
      continuous_const) (by simpa using hgt)).and ?_
    filter_upwards [eventually_lt_of_hasDerivAt_neg hd_deriv (by linarith)] with t ht
    simp only [sub_zero, one_smul] at ht; nlinarith [dist_nonneg (x := (1 - t) • v k) (y := w),
      dist_nonneg (x := v k) (y := w)]
  have hev_t1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 := eventually_lt_cont continuous_id
    zero_lt_one
  have hev_norm : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < ‖(1 - t) • v k‖ :=
    eventually_gt_cont (((continuous_const.sub continuous_id).smul continuous_const).norm) (by simpa
      using hk_gt2)
  obtain ⟨t, _, ht_lt1, hn_gt2, he1, he4, htdiag, htang⟩ := exists_pos_of_eventually_nhdsWithin
    (hev_t1.and (hev_norm.and ((hev_edge (v (k + 1)) (hv.1 (k + 1)).2 he_next).and
      ((hev_edge (v (k + 4)) (hv.1 (k + 4)).2 (by rw [dist_comm]; exact he_prev)).and
        (eventually_update_diag_ang5 he_hi hd_lo hv hdiag hv'_cont hv'0)))))
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  have hn_lt : ‖(1 - t) • v k‖ < ‖v k‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1t_pos]
    nlinarith [(hv.1 k).1]
  have hmem : v' t ∈ Poly5G e0_hi d_min := poly5G_update_mem he_hi hd_lo hd_hi hv k ((1 - t) • v k)
    ⟨hn_gt2.le, le_trans hn_lt.le (hv.1 k).2⟩ ⟨he1.1.le, le_trans he1.2 (hv.2.1 k).2⟩
    ⟨by rw [dist_comm]; exact he4.1.le, by
      rw [dist_comm]
      refine le_trans he4.2 ?_
      rw [dist_comm]
      simpa [f5_41] using (hv.2.1 (k + 4)).2⟩
    htdiag (fun p q _ => by rw [det3_smul_left]; exact mul_nonneg h1t_pos.le (hv.2.2.2.1 k p q ‹_›))
      htang
  have hsum_v' : ∑ i : Fin 5, rhoV ‖v' t i‖ * poly5Angle (v' t) i = rhoV ‖(1 - t) • v k‖ *
    poly5Angle v k + ∑ i ∈ Finset.univ.erase k, rhoV ‖v i‖ * poly5Angle v i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; congr 1
    · refine congrArg₂ (· * ·) (by simp [v']) ?_
      have hs : ∀ {a b : Fin 5}, a ≠ k → b ≠ k → dihTri (v' t k) (v' t a) (v' t b) = dihTri (v k) (v
        a) (v b) := fun ha hb => by
        simp only [v', Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb];
          exact dihTri_smul_a h1t_pos _ _ _
      have hne : ∀ d : Fin 5, d ≠ 0 → k + d ≠ k := fun d hd => (fin5_ne_add k hd).symm
      unfold poly5Angle; rw [hs (hne 1 (by decide)) (hne 2 (by decide)), hs (hne 2 (by decide)) (hne
        3 (by decide)), hs (hne 3 (by decide)) (hne 4 (by decide))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp only [v', Function.update_of_ne hik]; rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hmem i,
        poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv i]; congr 1
      by_cases h1 : i + 1 = k
      · have h4 : i + 4 ≠ k := fun h => absurd (add_left_cancel (h1.trans h.symm)) (by decide)
        simp only [v', Function.update_of_ne hik, h1, Function.update_self, Function.update_of_ne
          h4]; rw [← h1, dihTri_smul_b h1t_pos]
      · by_cases h4 : i + 4 = k
        · simp only [v', Function.update_of_ne hik, Function.update_of_ne h1, h4,
          Function.update_self]; rw [← h4, dihTri_smul_c h1t_pos]
        · simp only [v', Function.update_of_ne hik, Function.update_of_ne h1, Function.update_of_ne
          h4]
  have htau_lt : tau5 (v' t) < tau5 v := by
    have hrho_lt := rhoV_strictMono hn_lt; unfold tau5; rw [hsum_v', ← Finset.add_sum_erase
      Finset.univ _ (Finset.mem_univ k)]
    nlinarith [poly5G_ear_angle_pos he_hi hd_lo hv hdiag k]
  linarith [hmin (v' t) hmem]

/-! ## 3. Move 2 — Flat-Vertex Great-Circle Slide (`flat_vertex_edges_eq_or_gt`) -/

/-- Pure 3D geometry: if `v` lies in the convex cone of `{a, b}` (`det3 v a b = 0`, `dot3 (v × a) (v
× b) < 0`),
then `v = c1 • a + c2 • b` (`c1, c2 > 0`) and there exists a unit vector `u` in `span {a, b}`
orthogonal to `v` with `dot3 u a > 0` and `dot3 u b < 0`. -/
lemma flat_vertex_cone_decomp {v a b : V3}
    (hv : 0 < ‖v‖) (hva : 0 < ‖cross3 v a‖) (hvb : 0 < ‖cross3 v b‖)
    (hdet : det3 v a b = 0) (hneg : dot3 (cross3 v a) (cross3 v b) < 0)
    (hdenom_pos : 0 < ‖cross3 v b‖ * dot3 v a + ‖cross3 v a‖ * dot3 v b) :
    ∃ (c1 c2 : ℝ) (u : V3),
      0 < c1 ∧ 0 < c2 ∧ v = c1 • a + c2 • b ∧
      dot3 u u = 1 ∧ dot3 u v = 0 ∧ 0 < dot3 u a ∧ dot3 u b < 0 ∧
      ∃ α β : ℝ, u = α • a + β • b := by
  set pa : V3 := (‖v‖ ^ 2) • a - (dot3 v a) • v
  set pb : V3 := (‖v‖ ^ 2) • b - (dot3 v b) • v
  have hproj : ∀ w z : V3, dot3 ((‖v‖ ^ 2) • w - (dot3 v w) • v) z = ‖v‖ ^ 2 * dot3 w z - dot3 v w *
    dot3 v z := fun w z => by
    rw [dot3_sub_left, dot3_smul_left, dot3_smul_left]
  have hw_norm : ∀ w : V3, dot3 ((‖v‖ ^ 2) • w - (dot3 v w) • v) ((‖v‖ ^ 2) • w - (dot3 v w) • v) =
      ‖v‖ ^ 2 * ‖cross3 v w‖ ^ 2 := fun w => by
    have hcr : ‖cross3 v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - dot3 v w ^ 2 := by
      rw [← dot3_self (cross3 v w), dot3_cross3_cross3, dot3_self, dot3_self, dot3_comm w v]
      ring
    rw [hcr, hproj, dot3_sub_right, dot3_smul_right, dot3_smul_right, dot3_self, dot3_comm v ((‖v‖ ^
      2) • w - (dot3 v w) • v), hproj, dot3_comm w v, dot3_self]; ring
  have hpa_norm := hw_norm a; have hpb_norm := hw_norm b
  have hpab_dot : dot3 pa pb = ‖v‖ ^ 2 * dot3 (cross3 v a) (cross3 v b) := by
    rw [dot3_cross3_cross3, hproj, dot3_sub_right, dot3_smul_right, dot3_smul_right, dot3_comm a v,
      dot3_comm v pb, hproj, dot3_comm b v, dot3_self]; ring
  have hdot_eq : dot3 (cross3 v a) (cross3 v b) = -(‖cross3 v a‖ * ‖cross3 v b‖) := by
    have hid := four_x1_deltaX_add_deltaX4_sq (‖v‖^2) (‖a‖^2) (‖b‖^2) (dist a b ^ 2) (dist v b ^ 2)
      (dist v a ^ 2)
    rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ←
      four_norm_cross3_sq_eq_upsX, hdet] at hid; nlinarith [mul_pos hva hvb]
  set lam1 := ‖cross3 v b‖; set lam2 := ‖cross3 v a‖
  have hlin0 : lam1 • pa + lam2 • pb = 0 := by
    have h := norm_sub_smul_eq_zero_of_dot3 (a := lam1 • pa) (b := lam2 • pb) (r := -1)
      (by rw [dot3_smul_left, dot3_smul_right, hpab_dot, hdot_eq, ← dot3_self (lam2 • pb),
        dot3_smul_left, dot3_smul_right, hpb_norm]; dsimp only [lam1, lam2]; ring)
      (by rw [← dot3_self (lam1 • pa), dot3_smul_left, dot3_smul_right, hpa_norm, ← dot3_self (lam2
        • pb), dot3_smul_left, dot3_smul_right, hpb_norm]; dsimp only [lam1, lam2]; ring)
    rw [neg_one_smul] at h; exact add_eq_zero_iff_eq_neg.mpr h
  set denom := lam1 * dot3 v a + lam2 * dot3 v b
  have hv_eq : v = (lam1 * ‖v‖ ^ 2 / denom) • a + (lam2 * ‖v‖ ^ 2 / denom) • b := by
    ext i; have hi := congrArg (fun x : V3 => x.ofLp i) hlin0
    simp only [pa, pb, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hi
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdenom_pos.ne']; dsimp
      only [denom]; linarith
  set nrm := ‖v‖ * ‖cross3 v a‖; set u : V3 := nrm⁻¹ • pa
  refine ⟨lam1 * ‖v‖ ^ 2 / denom, lam2 * ‖v‖ ^ 2 / denom, u, by positivity, by positivity, hv_eq,
    by rw [dot3_smul_left, dot3_smul_right, hpa_norm]; dsimp only [nrm, lam2]; field_simp [hv.ne',
      hva.ne']; exact div_self hva.ne',
    by rw [dot3_smul_left, hproj, dot3_self, dot3_comm a v]; ring,
    by rw [dot3_smul_left, hproj, show ‖v‖ ^ 2 * dot3 a a - dot3 v a * dot3 v a = ‖cross3 v a‖ ^ 2
      by
         rw [← dot3_self (cross3 v a), dot3_cross3_cross3, dot3_self, dot3_self, dot3_comm a v]];
           positivity,
    by rw [dot3_smul_left, hproj, show ‖v‖ ^ 2 * dot3 a b - dot3 v a * dot3 v b = dot3 (cross3 v a)
      (cross3 v b) by
         rw [dot3_cross3_cross3, dot3_self, dot3_comm a v]; ring]; exact mul_neg_of_pos_of_neg
           (inv_pos.mpr (mul_pos hv hva)) hneg,
    nrm⁻¹ * (‖v‖ ^ 2 - dot3 v a * (lam1 * ‖v‖ ^ 2 / denom)), nrm⁻¹ * (-(dot3 v a * (lam2 * ‖v‖ ^ 2 /
      denom))), by
      ext i; have hvi := congrArg (fun x : V3 => x.ofLp i) hv_eq
      simp only [u, pa, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hvi ⊢; rw
        [hvi]; ring⟩

private lemma flat_slide_core {e0_hi d_min : ℝ} (he_lo : 2.52 ≤ e0_hi) (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hlex : ∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w)
    (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)))
    (k : Fin 5) (hflat : poly5Angle v k = Real.pi)
    (a_idx b_idx : Fin 5) (hab_pair : (a_idx = k + 1 ∧ b_idx = k + 4) ∨ (a_idx = k + 4 ∧ b_idx = k +
      1))
    (hgt_a : 2 < dist (v k) (v a_idx)) (heq_b : dist (v k) (v b_idx) = 2) :
    False := by
  have hnorm_pos : 0 < ‖v k‖ := by linarith [(hv.1 k).1]
  have hcr := fun {x y : Fin 5} (hxy : x ≠ y) => poly5G_cross3_pos he_hi hd_lo hv hxy
  have hc1 := hcr (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)); have hc4 := hcr (fin5_ne_add k (by
    decide : (4 : Fin 5) ≠ 0))
  have hc_a : 0 < ‖cross3 (v k) (v a_idx)‖ := by rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    assumption
  have hc_b : 0 < ‖cross3 (v k) (v b_idx)‖ := by rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    assumption
  have ha_ub : dist (v k) (v a_idx) ≤ 3.01 := by
    rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact le_trans (hv.2.1 k).2 (edgeHi5_le he_hi k)
    · have h := le_trans (hv.2.1 (k + 4)).2 (edgeHi5_le he_hi (k + 4))
      rwa [f5_41, dist_comm] at h
  have hdenom_pos : 0 < ‖cross3 (v k) (v b_idx)‖ * dot3 (v k) (v a_idx) + ‖cross3 (v k) (v a_idx)‖ *
    dot3 (v k) (v b_idx) := by
    have hda_ge : (-0.531 : ℝ) ≤ dot3 (v k) (v a_idx) := by
      have := dist_sq_eq_dot3 (v k) (v a_idx)
      nlinarith only [this, (hv.1 k).1, (hv.1 a_idx).1, ha_ub,
        dist_nonneg (x := v k) (y := v a_idx)]
    have hdb_ge : (2 : ℝ) ≤ dot3 (v k) (v b_idx) := by
      have := dist_sq_eq_dot3 (v k) (v b_idx)
      rw [heq_b] at this
      nlinarith only [this, (hv.1 k).1, (hv.1 b_idx).1]
    have hca_ge : (3.4 : ℝ) ≤ ‖cross3 (v k) (v a_idx)‖ := by
      have hu := upsX_ge_48_of_box301 (hv.1 k).1 (hv.1 k).2 (hv.1 a_idx).1 (hv.1 a_idx).2 hgt_a.le
        ha_ub
      have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm; simp only [hsq] at hu; nlinarith
        only [hu, four_norm_cross3_sq_eq_upsX (v k) (v a_idx), hc_a]
    have hcb_le : ‖cross3 (v k) (v b_idx)‖ ≤ 6.4 := by
      have hlaw : upsX (‖v k‖ ^ 2) (‖v b_idx‖ ^ 2) (dist (v k) (v b_idx) ^ 2) ≤ 4 * (‖v k‖ ^ 2 * ‖v
        b_idx‖ ^ 2) := by
        unfold upsX; nlinarith [sq_nonneg (‖v k‖ ^ 2 + ‖v b_idx‖ ^ 2 - dist (v k) (v b_idx) ^ 2)]
      nlinarith only [four_norm_cross3_sq_eq_upsX (v k) (v b_idx), hlaw, show ‖v k‖ ^ 2 ≤ 6.3504 by
        nlinarith only [(hv.1 k).1, (hv.1 k).2],
        show ‖v b_idx‖ ^ 2 ≤ 6.3504 by nlinarith only [(hv.1 b_idx).1, (hv.1 b_idx).2], hc_b]
    nlinarith only [hda_ge, hdb_ge, hca_ge, hcb_le, hc_b]
  have hpi : dihTri (v k) (v (k + 1)) (v (k + 4)) = Real.pi := by rwa [← poly5Angle_eq_dihTri_adj_G
    he_hi hd_lo hv k]
  have hcs := cos_sin_dihTri hnorm_pos hc1 hc4 (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 1 4 (by
    decide)))
  have hcross_neg_14 : dot3 (cross3 (v k) (v (k + 1))) (cross3 (v k) (v (k + 4))) < 0 := by
    have hc := hcs.1; rw [hpi, Real.cos_pi] at hc; linarith [(div_eq_iff (mul_pos hc1 hc4).ne').mp
      hc.symm, mul_pos hc1 hc4]
  have hdet0 : det3 (v k) (v a_idx) (v b_idx) = 0 := by
    have hsin := hcs.2; rw [hpi, Real.sin_pi] at hsin
    have hd0 : det3 (v k) (v (k + 1)) (v (k + 4)) = 0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp
      hsin.symm).resolve_right (mul_pos hc1 hc4).ne')).resolve_left hnorm_pos.ne'
    rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd0
    · rw [det3_swap, hd0, neg_zero]
  have hneg_ab : dot3 (cross3 (v k) (v a_idx)) (cross3 (v k) (v b_idx)) < 0 := by
    rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcross_neg_14
    · rwa [dot3_comm]
  obtain ⟨c1, c2, u, hc1', hc2', hvk_eq, hu1, huv, hua, hub, α, β, hu_span⟩ :=
    flat_vertex_cone_decomp hnorm_pos hc_a hc_b hdet0 hneg_ab hdenom_pos
  let vk_slide : ℝ → V3 := fun t => Real.cos t • v k + (‖v k‖ * Real.sin t) • u; let v' : ℝ → Fin 5
    → V3 := fun t => Function.update v k (vk_slide t)
  have hnorm_slide : ∀ t : ℝ, ‖vk_slide t‖ = ‖v k‖ := fun t => sq_eq_sq₀ (norm_nonneg _)
    hnorm_pos.le |>.mp (by
    rw [← dot3_self, dot3_add_left, dot3_add_right, dot3_add_right, dot3_smul_left, dot3_smul_left,
      dot3_smul_left, dot3_smul_left,
      dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_self, dot3_comm (v k)
        u, huv, hu1]; nlinarith [Real.sin_sq_add_cos_sq t])
  have hslide_comb : ∀ t : ℝ, vk_slide t = (Real.cos t * c1 + ‖v k‖ * Real.sin t * α) • v a_idx +
    (Real.cos t * c2 + ‖v k‖ * Real.sin t * β) • v b_idx := fun t => by
    ext i; have h1 := congrArg (fun x : V3 => x.ofLp i) hvk_eq; have h2 := congrArg (fun x : V3 =>
      x.ofLp i) hu_span
    simp only [vk_slide, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2]; ring
  have hv'_cont : Continuous v' := continuous_pi fun i => by
    by_cases hik : i = k; · subst hik; simp only [v', Function.update_self]; exact
      (Real.continuous_cos.smul continuous_const).add ((continuous_const.mul
      Real.continuous_sin).smul continuous_const)
    · simp only [v', Function.update_of_ne hik]; exact continuous_const
  have hv'0 : v' 0 = v := by ext i; by_cases hik : i = k <;> simp [v', vk_slide, hik]
  have hderiv_dist : ∀ w : V3, HasDerivAt (fun t => dist (vk_slide t) w ^ 2) (-2 * ‖v k‖ * dot3 u w)
    0 := fun w => by
    rw [show (fun t => dist (vk_slide t) w ^ 2) = fun t => ‖v k‖ ^ 2 + ‖w‖ ^ 2 - 2 * (Real.cos t *
      dot3 (v k) w + ‖v k‖ * Real.sin t * dot3 u w) from
      funext fun t => by rw [dist_sq_eq_dot3, hnorm_slide t, dot3_add_left, dot3_smul_left,
        dot3_smul_left]]
    exact ((hasDerivAt_const 0 (‖v k‖ ^ 2 + ‖w‖ ^ 2)).sub (((Real.hasDerivAt_cos 0).mul_const (dot3
      (v k) w) |>.add
      (((Real.hasDerivAt_sin 0).const_mul ‖v k‖).mul_const (dot3 u w))).const_mul 2)).congr_deriv
        (by rw [Real.sin_zero, Real.cos_zero]; ring)
  have hev_a_lt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (vk_slide t) (v a_idx) < dist (v k)
    (v a_idx) := by
    filter_upwards [eventually_lt_of_hasDerivAt_neg (hderiv_dist (v a_idx)) (by nlinarith)] with t
      ht
    simp only [vk_slide, Real.cos_zero, Real.sin_zero, one_smul, mul_zero, zero_smul,
      add_zero] at ht
    nlinarith [dist_nonneg (x := vk_slide t) (y := v a_idx), dist_nonneg (x := v k) (y := v a_idx)]
  have hev_b_gt2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist (vk_slide t) (v b_idx) := by
    filter_upwards [eventually_gt_of_hasDerivAt_pos (hderiv_dist (v b_idx)) (by nlinarith)] with t
      ht
    simp only [vk_slide, Real.cos_zero, Real.sin_zero, one_smul, mul_zero, zero_smul, add_zero,
      heq_b] at ht; nlinarith [dist_nonneg (x := vk_slide t) (y := v b_idx)]
  have hev_pos : ∀ p q : ℝ, 0 < p → ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < Real.cos t * p + ‖v
    k‖ * Real.sin t * q :=
    fun p q hp => eventually_gt_cont (by fun_prop) (by simpa using hp)
  have hev_a_gt2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist (vk_slide t) (v a_idx) :=
    eventually_gt_cont (by unfold vk_slide; fun_prop) (by simpa [vk_slide] using hgt_a)
  have hev_b_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (vk_slide t) (v b_idx) < 2.52 :=
    eventually_lt_cont (by unfold vk_slide; fun_prop) (by simp [vk_slide, heq_b]; norm_num)
  obtain ⟨t, _, ha_lt, ha_gt2, hb_gt2, hb_le, htc1, htc2, htdiag, htang⟩ :=
    exists_pos_of_eventually_nhdsWithin
    (hev_a_lt.and (hev_a_gt2.and (hev_b_gt2.and (hev_b_le.and ((hev_pos c1 α hc1').and ((hev_pos c2
      β hc2').and (eventually_update_diag_ang5 he_hi hd_lo hv hdiag hv'_cont hv'0)))))))
  set γ1 := Real.cos t * c1 + ‖v k‖ * Real.sin t * α; set γ2 := Real.cos t * c2 + ‖v k‖ * Real.sin t
    * β
  have hcomb : vk_slide t = γ1 • v a_idx + γ2 • v b_idx := hslide_comb t
  have hedge_k : 2 ≤ dist (vk_slide t) (v (k + 1)) ∧ dist (vk_slide t) (v (k + 1)) ≤ edgeHi5 e0_hi k
    := by
    rcases hab_pair with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact ⟨ha_gt2.le, le_trans ha_lt.le (hv.2.1 k).2⟩
    · exact ⟨hb_gt2.le, le_trans hb_le.le (edgeHi5_ge he_lo k)⟩
  have hedge_4 : 2 ≤ dist (v (k + 4)) (vk_slide t) ∧ dist (v (k + 4)) (vk_slide t) ≤ edgeHi5 e0_hi
    (k + 4) := by
    rw [dist_comm]; rcases hab_pair with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact ⟨hb_gt2.le, le_trans hb_le.le (edgeHi5_ge he_lo (k + 4))⟩
    · exact ⟨ha_gt2.le, le_trans ha_lt.le (by have h := (hv.2.1 (k + 4)).2; rwa [f5_41, dist_comm]
      at h)⟩
  have hdet_s : ∀ p q : Fin 5, IsCyclic5 k p q → 0 ≤ det3 (vk_slide t) (v p) (v q) := fun p q hkpq
    => by
    rw [hcomb, det3_add_left, det3_smul_left, det3_smul_left]
    have hdet_idx : ∀ idx, (idx = k + 1 ∨ idx = k + 4) → 0 ≤ det3 (v idx) (v p) (v q) := fun idx
      hidx => by
      have hcases : (idx = p ∨ idx = q) ∨ IsCyclic5 idx p q := by
        rcases hidx with rfl | rfl
        · exact f5_cyc_adj1 k p q hkpq
        · exact f5_cyc_adj4 k p q hkpq
      rcases hcases with (rfl | rfl) | hc
      · rw [det3_self_left]
      · rw [det3_cyclic, det3_self_right]
      · exact hv.2.2.2.1 _ _ _ hc
    have := hdet_idx a_idx (by rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp); have := hdet_idx
      b_idx (by rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp); positivity
  have hmem : v' t ∈ Poly5G e0_hi d_min := poly5G_update_mem he_hi hd_lo hd_hi hv k (vk_slide t) (by
    rw [hnorm_slide]; exact hv.1 k) hedge_k hedge_4 htdiag hdet_s htang
  have hne1 : k + 1 ≠ k := (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)).symm; have hne4 : k + 4 ≠ k
    := (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0)).symm
  have htau_eq : tau5 (v' t) = tau5 v := by
    rw [tau5_eq_ear_add_rest_G he_hi hd_lo hmem k, tau5_eq_ear_add_rest_G he_hi hd_lo hv k]
    simp only [v', Function.update_self, Function.update_of_ne hne1, Function.update_of_ne
      (fin5_ne_add k (by decide : (2 : Fin 5) ≠ 0)).symm,
      Function.update_of_ne (fin5_ne_add k (by decide : (3 : Fin 5) ≠ 0)).symm,
        Function.update_of_ne hne4]
    have hflat_tau : ∀ x : V3, ∀ p1 p4 : ℝ, 0 < p1 → 0 < p4 → x = p1 • v a_idx + p4 • v b_idx → 0 <
      ‖cross3 x (v (k + 1))‖ → 0 < ‖cross3 x (v (k + 4))‖ →
        tauTri x (v (k + 1)) (v (k + 4)) = rhoV ‖x‖ * Real.pi - (Real.pi + sol0V) := fun x p1 p4 hp1
          hp4 hx hcx1 hcx4 => by
      have hc14 := poly5G_cross3_pos he_hi hd_lo hv (f5_1_ne_4 k)
      rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact flat_tauTri_eq hp1 hp4 hx hc14 hcx1 hcx4
      · exact flat_tauTri_eq hp4 hp1 (by rwa [add_comm]) hc14 hcx1 hcx4
    have hc_s1 := poly5G_cross3_pos he_hi hd_lo hmem (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0))
    have hc_s4 := poly5G_cross3_pos he_hi hd_lo hmem (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0))
    simp only [v', Function.update_self, Function.update_of_ne hne1,
      Function.update_of_ne hne4] at hc_s1 hc_s4
    rw [hflat_tau (vk_slide t) γ1 γ2 htc1 htc2 hcomb hc_s1 hc_s4, hflat_tau (v k) c1 c2 hc1' hc2'
      hvk_eq hc1 hc4, hnorm_slide t]
  have hbb_lt : bbIndex5 (v' t) < bbIndex5 v := by
    unfold bbIndex5; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_,
      fun heq_set => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases hi1 : i = k
      · subst hi1; simp only [v', Function.update_self, Function.update_of_ne (fin5_ne_add i (by
        decide : (1 : Fin 5) ≠ 0)).symm] at hi; rcases hab_pair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
        linarith
      · by_cases hi4 : i = k + 4
        · subst hi4; simp only [v', f5_41, Function.update_self, Function.update_of_ne hne4,
          dist_comm (v (k + 4))] at hi; rcases hab_pair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> linarith
        · simpa only [v', Function.update_of_ne hi1, Function.update_of_ne (f5_succ_ne i k hi4)]
            using hi
    · rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hm : k + 4 ∈ Finset.univ.filter (fun i : Fin 5 => dist (v i) (v (i + 1)) = 2) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f5_41]
          rw [dist_comm]
          exact heq_b
        rw [← heq_set] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f5_41, v',
          Function.update_self, Function.update_of_ne hne4, dist_comm (v (k + 4))] at hm; linarith
      · have hm : k ∈ Finset.univ.filter (fun i : Fin 5 => dist (v i) (v (i + 1)) = 2) := by
          simpa using heq_b
        rw [← heq_set] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v',
          Function.update_self, Function.update_of_ne (fin5_ne_add k (by decide : (1 : Fin 5) ≠
          0)).symm] at hm; linarith
  have := hlex (v' t) hmem htau_eq; omega

/-- **Move 2 (Flat-Vertex Edge Parity)**: At a lex-minimizer with all diagonals `> 3.01`,
a flat vertex `poly5Angle v k = π` CANNOT have one incident edge `= 2` and the other `> 2`! -/
theorem flat_vertex_edges_eq_or_gt {e0_hi d_min : ℝ} (he_lo : 2.52 ≤ e0_hi) (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hlex : ∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w)
    (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)))
    (k : Fin 5) (hflat : poly5Angle v k = Real.pi) :
    (dist (v (k + 4)) (v k) = 2 ↔ dist (v k) (v (k + 1)) = 2) := by
  constructor
  · intro h4; by_contra h1
    exact flat_slide_core he_lo he_hi hd_lo hd_hi hv hlex hdiag k hflat (k + 1) (k + 4) (Or.inl
      ⟨rfl, rfl⟩)
      (lt_of_le_of_ne (hv.2.1 k).1 (Ne.symm h1)) (by rw [dist_comm]; exact h4)
  · intro h1; by_contra h4
    have h4le : 2 ≤ dist (v (k + 4)) (v k) := by have h := (hv.2.1 (k + 4)).1; rwa [f5_41] at h
    exact flat_slide_core he_lo he_hi hd_lo hd_hi hv hlex hdiag k hflat (k + 4) (k + 1) (Or.inr
      ⟨rfl, rfl⟩)
      (by rw [dist_comm]; exact lt_of_le_of_ne h4le (Ne.symm h4)) h1

/-! ## 4. Move 3 — 1-Vertex Rodrigues Rotation (`rodrigues (v (k+4)) θ (v k)`) -/

lemma cross3_antiparallel_of_dihTri_pi {a b c : V3}
    (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖) (hpi : dihTri a b c = Real.pi) :
    cross3 a c = -(‖cross3 a c‖ / ‖cross3 a b‖) • cross3 a b := by
  have hcos : dot3 (cross3 a b) (cross3 a c) / (‖cross3 a b‖ * ‖cross3 a c‖) = -1 := by
    have hcs : dot3 (cross3 a b) (cross3 a c) ^ 2 ≤ ‖cross3 a b‖ ^ 2 * ‖cross3 a c‖ ^ 2 := by
      have h := dot3_cross3_cross3 (cross3 a b) (cross3 a c) (cross3 a b) (cross3 a c)
      rw [dot3_self, dot3_self, dot3_self, dot3_comm (cross3 a c)] at h; nlinarith [sq_nonneg
        ‖cross3 (cross3 a b) (cross3 a c)‖]
    have hden := mul_pos hab hac
    have h2 := congrArg Real.cos ((dihTri_eq_arccos hab hac).symm.trans hpi)
    rwa [Real.cos_arccos (by rw [le_div_iff₀ hden]; nlinarith) (by rw [div_le_one hden]; nlinarith),
      Real.cos_pi] at h2
  have hdot : dot3 (cross3 a b) (cross3 a c) = -(‖cross3 a b‖ * ‖cross3 a c‖) := by
    linarith [(div_eq_iff (mul_pos hab hac).ne').mp hcos]
  simpa [neg_smul] using norm_sub_smul_eq_zero_of_dot3 (r := -(‖cross3 a c‖ / ‖cross3 a b‖))
    (by rw [dot3_comm, hdot]; field_simp [hab.ne']) (by rw [neg_sq]; field_simp [hab.ne'])

lemma det3_pos_of_dihTri_lt_pi {a b c : V3} (ha : 0 < ‖a‖) (hab : 0 < ‖cross3 a b‖) (hac : 0 <
  ‖cross3 a c‖)
    (hdet : 0 ≤ det3 a b c) (hpos : 0 < dihTri a b c) (hlt : dihTri a b c < Real.pi) : 0 < det3 a b
      c := by
  have hsin := (cos_sin_dihTri ha hab hac hdet).2; have hs := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  nlinarith [(div_eq_iff (mul_pos hab hac).ne').mp hsin.symm, mul_pos hab hac]

private lemma rodrigues_det3_deriv_pos {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (_hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i +
      2)))
    (k : Fin 5) (hk_lt : poly5Angle v k < Real.pi) (hdet_ear_pos : 0 < det3 (v (k + 4)) (v k) (v (k
      + 1)))
    (hobtuse_dot : poly5Angle v (k + 1) = Real.pi → dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v (k +
      1)) (v k)) < 0)
    {p q : Fin 5} (hkpq : IsCyclic5 k p q) (hzero : det3 (v k) (v p) (v q) = 0) :
    0 < dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v p) (v q)) := by
  have hcr : ∀ {a b : Fin 5}, a ≠ b → 0 < ‖cross3 (v (k + a)) (v (k + b))‖ := fun hab =>
    poly5G_cross3_pos he_hi hd_lo hv ((add_right_injective k).ne_iff.mpr hab)
  have hnorm_pos : ∀ i : Fin 5, 0 < ‖v i‖ := fun i => by linarith [(hv.1 i).1]
  have hc01 : 0 < ‖cross3 (v k) (v (k + 1))‖ := by simpa using hcr (by decide : (0 : Fin 5) ≠ 1)
  have hc02 : 0 < ‖cross3 (v k) (v (k + 2))‖ := by simpa using hcr (by decide : (0 : Fin 5) ≠ 2)
  have hc03 : 0 < ‖cross3 (v k) (v (k + 3))‖ := by simpa using hcr (by decide : (0 : Fin 5) ≠ 3)
  have hc04 : 0 < ‖cross3 (v k) (v (k + 4))‖ := by simpa using hcr (by decide : (0 : Fin 5) ≠ 4)
  have hc40 : 0 < ‖cross3 (v (k + 4)) (v k)‖ := by simpa using hcr (by decide : (4 : Fin 5) ≠ 0)
  have hc10 : 0 < ‖cross3 (v (k + 1)) (v k)‖ := by simpa using hcr (by decide : (1 : Fin 5) ≠ 0)
  have hc12 := hcr (by decide : (1 : Fin 5) ≠ 2); have hc13 := hcr (by decide : (1 : Fin 5) ≠ 3);
    have hc14 := hcr (by decide : (1 : Fin 5) ≠ 4)
  have hc41 := hcr (by decide : (4 : Fin 5) ≠ 1); have hc42 := hcr (by decide : (4 : Fin 5) ≠ 2);
    have hc43 := hcr (by decide : (4 : Fin 5) ≠ 3)
  have dih_nn : ∀ {a b c : V3}, 0 < ‖cross3 a b‖ → 0 < ‖cross3 a c‖ → 0 ≤ dihTri a b c := fun hab
    hac => by rw [dihTri_eq_arccos hab hac]; exact Real.arccos_nonneg _
  have dih_le : ∀ {a b c : V3}, 0 < ‖cross3 a b‖ → 0 < ‖cross3 a c‖ → dihTri a b c ≤ Real.pi := fun
    hab hac => by rw [dihTri_eq_arccos hab hac]; exact Real.arccos_le_pi _
  have dih_pos_of_det : ∀ {a b c : Fin 5}, 0 < ‖cross3 (v a) (v b)‖ → 0 < ‖cross3 (v a) (v c)‖ → 0 <
    det3 (v a) (v b) (v c) → 0 < dihTri (v a) (v b) (v c) := fun {a b c} hab hac hd => by
    have h1 := (cos_sin_dihTri (hnorm_pos a) hab hac hd.le).2; have hnn := dih_nn hab hac
    by_contra hle0; have h0 : dihTri (v a) (v b) (v c) = 0 := by linarith
    have hs : 0 < Real.sin (dihTri (v a) (v b) (v c)) := by
      rw [h1]
      exact div_pos (mul_pos (hnorm_pos a) hd) (mul_pos hab hac)
    rw [h0, Real.sin_zero] at hs; linarith
  have h40_pos := dih_pos_of_det hc40 hc41 hdet_ear_pos
  have h140_pos := dih_pos_of_det hc14 hc10 (by rw [det3_cyclic]; exact hdet_ear_pos)
  have finish_k4 : ∀ j : Fin 5, 0 < ‖cross3 (v (k + 4)) (v j)‖ → dihTri (v (k + 4)) (v k) (v j) =
    Real.pi →
      0 < dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v j) (v (k + 4))) := fun j hcj hpi => by
    rw [cross3_anticomm (v (k + 4)) (v j), cross3_antiparallel_of_dihTri_pi hc40 hcj hpi, neg_smul,
      neg_neg, dot3_smul_right, dot3_self]; positivity
  have finish_k1 : ∀ j : Fin 5, 0 < ‖cross3 (v (k + 1)) (v j)‖ → poly5Angle v (k + 1) = Real.pi →
      dihTri (v (k + 1)) (v j) (v k) = Real.pi → 0 < dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v (k +
        1)) (v j)) := fun j hcj hpi1 hpi => by
    rw [cross3_antiparallel_of_dihTri_pi hc10 hcj (by rw [dihTri_sym, hpi]), dot3_smul_right]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos hcj hc10)) (hobtuse_dot hpi1)
  have hpi_of_det : ∀ {a b c : Fin 5}, 0 < ‖cross3 (v a) (v b)‖ → 0 < ‖cross3 (v a) (v c)‖ → 0 ≤
    det3 (v a) (v b) (v c) →
      0 < dihTri (v a) (v b) (v c) → dihTri (v a) (v b) (v c) ≤ Real.pi → det3 (v a) (v b) (v c) = 0
        → dihTri (v a) (v b) (v c) = Real.pi :=
    fun {a b c} hab hac hnn hpos hle hd0 => by
    by_contra hne
    linarith [det3_pos_of_dihTri_lt_pi (hnorm_pos a) hab hac hnn hpos (lt_of_le_of_ne hle hne)]
  have hpi1_of_det012 : det3 (v k) (v (k + 1)) (v (k + 2)) = 0 → poly5Angle v (k + 1) = Real.pi :=
    fun hd012 => by
    have hpa1 := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (k + 1); rw [f5_11, f5_14] at hpa1
    have hgt0 : 0 < dihTri (v (k + 1)) (v (k + 2)) (v k) := by
      rw [← hpa1]
      unfold poly5Angle
      rw [f5_11, f5_12, f5_13, f5_14]
      linarith [dih_nn hc12 hc13, dih_nn hc13 hc14]
    rw [hpa1]
    exact hpi_of_det hc12 hc10 (by
      have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 1) 1 4 (by decide))
      rwa [f5_11, f5_14] at this)
      hgt0 (by rw [← hpa1]; exact hv.2.2.2.2 (k + 1)) (by
        rw [det3_cyclic, det3_cyclic]
        exact hd012)
  rcases f5_cyc_k_cases k p q hkpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl,
    rfl⟩ | ⟨rfl, rfl⟩
  · exfalso; rw [det3_cyclic] at hdet_ear_pos; linarith
  · have hle := hv.2.2.2.2 (k + 4); unfold poly5Angle at hle; rw [f5_41, f5_42, f5_43, f5_44] at hle
    have := dihTri_add_of_det3_nonneg (hnorm_pos (k + 4)) hc40 hc41 hc42 hdet_ear_pos.le
      (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 4) 2 3 (by decide)); rwa [f5_42, f5_43] at
        this) (by linarith [dih_nn hc42 hc43])
    exact finish_k4 (k + 2) hc42 (hpi_of_det hc40 hc42 (by
      have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 4) 1 3 (by decide))
      rwa [f5_41, f5_43] at this)
      (by linarith [dih_nn hc41 hc42, h40_pos]) (dih_le hc40 hc42) (by
        rw [det3_cyclic]
        exact hzero))
  · have hpa := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (k + 4); rw [f5_41, f5_44] at hpa
    have hgt0 : 0 < dihTri (v (k + 4)) (v k) (v (k + 3)) := by
      rw [← hpa]
      unfold poly5Angle
      rw [f5_41, f5_42, f5_43, f5_44]
      linarith [dih_nn hc41 hc42, dih_nn hc42 hc43, h40_pos]
    exact finish_k4 (k + 3) hc43 (hpi_of_det hc40 hc43 (by
      have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 4) 1 4 (by decide))
      rwa [f5_41, f5_44] at this)
      hgt0 (by rw [← hpa]; exact hv.2.2.2.2 (k + 4)) (by rw [det3_cyclic]; exact hzero))
  · have hpi1 := hpi1_of_det012 hzero; have hpa1 := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (k +
    1); rw [f5_11, f5_14] at hpa1
    exact finish_k1 (k + 2) hc12 hpi1 (by rw [← hpa1, hpi1])
  · have hle := hv.2.2.2.2 (k + 1); unfold poly5Angle at hle; rw [f5_11, f5_12, f5_13, f5_14] at hle
    have := dihTri_add_of_det3_nonneg (hnorm_pos (k + 1)) hc13 hc14 hc10 (by
      have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 1) 2 3 (by decide))
      rwa [f5_12, f5_13] at this)
      (by rw [det3_cyclic]; exact hdet_ear_pos.le) (by linarith [dih_nn hc12 hc13])
    have hdih_pi := hpi_of_det hc13 hc10 (by
      have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 1) 2 4 (by decide))
      rwa [f5_12, f5_14] at this)
      (by linarith [dih_nn hc13 hc14, h140_pos]) (dih_le hc13 hc10) (by
        rw [det3_cyclic, det3_cyclic]
        exact hzero)
    exact finish_k1 (k + 3) hc13 (by
      unfold poly5Angle
      rw [f5_11, f5_12, f5_13, f5_14]
      linarith [dih_nn hc12 hc13]) hdih_pi
  · obtain ⟨μ, hμ_ne, hμ_eq⟩ := cross3_collinear_of_det3_zero5 hc02 (hcr (by decide : (2 : Fin 5) ≠
    3)) hzero
    rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
    · have hd_024_nn := hv.2.2.2.1 _ _ _ (isCyclic5_shift k 2 4 (by decide))
      have hd_234_nn : 0 ≤ det3 (v (k + 2)) (v (k + 3)) (v (k + 4)) := by
        have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 2) 1 2 (by decide))
        rwa [show k + 2 + 1 = k + 3 by fin_cases k <;> decide, show k + 2 + 2 = k + 4 by fin_cases k
          <;> decide] at this
      have hd_eq : det3 (v (k + 2)) (v (k + 3)) (v (k + 4)) = μ * det3 (v k) (v (k + 2)) (v (k + 4))
        := by
        rw [det3_cyclic, det3_cyclic, det3_cyclic (v k), det3_cyclic (v (k + 2))]; unfold det3; rw
          [hμ_eq, dot3_smul_right]
      have hd_024_zero : det3 (v k) (v (k + 2)) (v (k + 4)) = 0 := by nlinarith
      have hadd := dihTri_add_of_det3_nonneg (hnorm_pos k) hc02 hc03 hc04
        (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 2 3 (by decide))) (hv.2.2.2.1 _ _ _ (isCyclic5_shift k
          3 4 (by decide))) (by unfold poly5Angle at hk_lt; linarith [dih_nn hc01 hc02])
      have hdih0 : dihTri (v k) (v (k + 2)) (v (k + 4)) = 0 := by
        by_contra hne0
        have hpos := lt_of_le_of_ne (dih_nn hc02 hc04) (Ne.symm hne0)
        have hlt : dihTri (v k) (v (k + 2)) (v (k + 4)) < Real.pi := by
          unfold poly5Angle at hk_lt
          linarith [dih_nn hc01 hc02]
        linarith [det3_pos_of_dihTri_lt_pi (hnorm_pos k) hc02 hc04 hd_024_nn hpos hlt]
      have hcos1 := (cos_sin_dihTri (hnorm_pos k) hc02 hc04 hd_024_nn).1
      rw [hdih0, Real.cos_zero] at hcos1
      have hdot_pos : 0 < dot3 (cross3 (v k) (v (k + 2))) (cross3 (v k) (v (k + 4))) := by
        linarith [(div_eq_iff (mul_pos hc02 hc04).ne').mp hcos1.symm, mul_pos hc02 hc04]
      rw [hμ_eq, dot3_smul_right, cross3_anticomm (v k) (v (k + 4)),
        show dot3 (-(cross3 (v k) (v (k + 4)))) (cross3 (v k) (v (k + 2))) = -(dot3 (cross3 (v k) (v
          (k + 2))) (cross3 (v k) (v (k + 4)))) by rw [dot3_comm]; unfold dot3; simp; ring]
      exact mul_pos_of_neg_of_neg hμ_neg (by linarith)
    · have hd_012_nn := hv.2.2.2.1 _ _ _ (isCyclic5_shift k 1 2 (by decide))
      have hd_123_nn : 0 ≤ det3 (v (k + 1)) (v (k + 2)) (v (k + 3)) := by
        have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 1) 1 2 (by decide))
        rwa [f5_11, f5_12] at this
      have hd_eq : det3 (v (k + 1)) (v (k + 2)) (v (k + 3)) = -(μ * det3 (v k) (v (k + 1)) (v (k +
        2))) := by
        have h1 : det3 (v (k + 1)) (v (k + 2)) (v (k + 3)) = μ * det3 (v (k + 1)) (v k) (v (k + 2))
          := by unfold det3; rw [hμ_eq, dot3_smul_right]
        rw [h1, det3_cyclic (v (k + 1)), det3_swap (v k)]; ring
      have hd_012_zero : det3 (v k) (v (k + 1)) (v (k + 2)) = 0 := by nlinarith
      have hdih0 : dihTri (v k) (v (k + 1)) (v (k + 2)) = 0 := by
        by_contra hne0
        have hpos := lt_of_le_of_ne (dih_nn hc01 hc02) (Ne.symm hne0)
        have hlt : dihTri (v k) (v (k + 1)) (v (k + 2)) < Real.pi := by
          unfold poly5Angle at hk_lt
          linarith [dih_nn hc02 hc03, dih_nn hc03 hc04]
        linarith [det3_pos_of_dihTri_lt_pi (hnorm_pos k) hc01 hc02 hd_012_nn hpos hlt]
      have hcos1 := (cos_sin_dihTri (hnorm_pos k) hc01 hc02 hd_012_nn).1
      rw [hdih0, Real.cos_zero] at hcos1
      have hpar012 : cross3 (v k) (v (k + 2)) = (‖cross3 (v k) (v (k + 2))‖ / ‖cross3 (v k) (v (k +
        1))‖) • cross3 (v k) (v (k + 1)) :=
        norm_sub_smul_eq_zero_of_dot3 (by rw [dot3_comm, show dot3 (cross3 (v k) (v (k + 1)))
          (cross3 (v k) (v (k + 2))) = ‖cross3 (v k) (v (k + 1))‖ * ‖cross3 (v k) (v (k + 2))‖ by
          linarith [(div_eq_iff (mul_pos hc01 hc02).ne').mp hcos1.symm]]; field_simp [hc01.ne']) (by
          field_simp [hc01.ne'])
      have hobt := hobtuse_dot (hpi1_of_det012 hd_012_zero)
      rw [hμ_eq, hpar012, dot3_smul_right, dot3_smul_right, cross3_anticomm (v (k + 1)) (v k),
        show dot3 (cross3 (v (k + 4)) (v k)) (-(cross3 (v (k + 1)) (v k))) = -(dot3 (cross3 (v (k +
          4)) (v k)) (cross3 (v (k + 1)) (v k))) by unfold dot3; simp; ring, norm_neg]
      exact mul_pos hμ_pos (mul_pos (div_pos hc02 hc10) (by linarith))

/-- **Move 3 (1-Vertex Rodrigues Rotation)**:
If `v` minimizes `tau5` on `Poly5 d_min`, all diagonals are `> 3.01`, `poly5Angle v k < π`,
AND (`poly5Angle v (k+1) < π` OR `π / 2 < poly5Angle v k`), then **`dist (v k) (v (k+1)) = 2`**! -/
theorem rodrigues_shrink_edge_eq_two {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hmin : ∀ w ∈ Poly5G e0_hi d_min, tau5 v ≤ tau5 w)
    (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)))
    (k : Fin 5)
    (hk_lt : poly5Angle v k < Real.pi)
    (h_next_or_obtuse : poly5Angle v (k + 1) < Real.pi ∨ Real.pi / 2 < poly5Angle v k) :
    dist (v k) (v (k + 1)) = 2 := by
  by_contra hne
  have he_gt2 : 2 < dist (v k) (v (k + 1)) := lt_of_le_of_ne (hv.2.1 k).1 (Ne.symm hne)
  have hcr := fun {x y : Fin 5} (hxy : x ≠ y) => poly5G_cross3_pos he_hi hd_lo hv hxy
  have hc1 := hcr (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)); have hc4 := hcr (fin5_ne_add k (by
    decide : (4 : Fin 5) ≠ 0))
  have hnorm_pos : ∀ i : Fin 5, 0 < ‖v i‖ := fun i => by linarith [(hv.1 i).1]
  have hu_ne : v (k + 4) ≠ 0 := norm_pos_iff.mp (hnorm_pos (k + 4))
  have hk_pos := poly5G_ear_angle_pos he_hi hd_lo hv hdiag k
  have hdet_ear_pos : 0 < det3 (v (k + 4)) (v k) (v (k + 1)) := by
    rw [det3_cyclic]
    have h_eq := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k
    rw [h_eq] at hk_pos hk_lt
    exact det3_pos_of_dihTri_lt_pi (hnorm_pos k) hc1 hc4 (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 1 4
      (by decide))) hk_pos hk_lt
  have hobtuse_dot : poly5Angle v (k + 1) = Real.pi → dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v (k
    + 1)) (v k)) < 0 := fun hpi1 => by
    have hobt : Real.pi / 2 < poly5Angle v k := by rcases h_next_or_obtuse with hlt1 | hobt <;>
      linarith
    rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k] at hobt
    have hcos_neg := Real.cos_neg_of_pi_div_two_lt_of_lt hobt (by
      linarith [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k])
    rw [(cos_sin_dihTri (hnorm_pos k) hc1 hc4 (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 1 4 (by
      decide)))).1] at hcos_neg
    rw [cross3_anticomm (v k) (v (k + 4)), cross3_anticomm (v k) (v (k + 1)), dot3_comm, show ∀ x y
      : V3, dot3 (-x) (-y) = dot3 x y from fun x y => by unfold dot3; simp]
    linarith [(div_lt_iff₀ (mul_pos hc1 hc4)).mp hcos_neg]
  let v' : ℝ → Fin 5 → V3 := fun θ => Function.update v k (rodrigues (v (k + 4)) θ (v k))
  have hv'_cont : Continuous v' := continuous_pi fun i => by
    by_cases hik : i = k
    · subst hik
      simp only [v', Function.update_self]
      exact continuous_rodrigues _ _
    · simp only [v', Function.update_of_ne hik]; exact continuous_const
  have hv'0 : v' 0 = v := by ext i; by_cases hik : i = k <;> simp [v', rodrigues_zero, hik]
  have hev_e_lt : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (rodrigues (v (k + 4)) θ (v k)) (v (k
    + 1)) < dist (v k) (v (k + 1)) := by
    filter_upwards [eventually_lt_of_hasDerivAt_neg (hasDerivAt_dist_sq_rodrigues hu_ne (v k) (v (k
      + 1))) (by have := inv_pos.mpr (hnorm_pos (k + 4)); nlinarith)] with θ hθ
    rw [rodrigues_zero] at hθ; nlinarith [dist_nonneg (x := rodrigues (v (k + 4)) θ (v k)) (y := v
      (k + 1)), dist_nonneg (x := v k) (y := v (k + 1))]
  have hev_det : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ p q : Fin 5, IsCyclic5 k p q → 0 ≤ det3
    (rodrigues (v (k + 4)) θ (v k)) (v p) (v q) := by
    rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q; rw
      [Filter.eventually_all]; intro hkpq
    by_cases hpos : 0 < det3 (v k) (v p) (v q)
    · filter_upwards [eventually_gt_cont (continuous_det3.comp ((continuous_rodrigues _ _).prodMk
      (continuous_const.prodMk continuous_const)))
        (by simpa [rodrigues_zero] using hpos)] with θ hθ; exact hθ.le
    · have hzero : det3 (v k) (v p) (v q) = 0 := le_antisymm (le_of_not_gt hpos) (hv.2.2.2.1 _ _ _
      hkpq)
      have hd_pos := mul_pos (inv_pos.mpr (hnorm_pos (k + 4))) (rodrigues_det3_deriv_pos he_hi hd_lo
        hv hdiag k hk_lt hdet_ear_pos hobtuse_dot hkpq hzero)
      filter_upwards [eventually_gt_of_hasDerivAt_pos (hasDerivAt_det3_rodrigues (v (k + 4)) (v k)
        (v p) (v q)) hd_pos] with θ hθ; rw [rodrigues_zero, hzero] at hθ; exact hθ.le
  obtain ⟨θ, _, he_lt, he_gt2', ⟨htdiag, htang⟩, htdet⟩ := exists_pos_of_eventually_nhdsWithin
    (hev_e_lt.and ((eventually_gt_cont ((continuous_rodrigues _ _).dist continuous_const) (by simpa
      [rodrigues_zero] using he_gt2)).and
      ((eventually_update_diag_ang5 he_hi hd_lo hv hdiag hv'_cont hv'0).and hev_det)))
  have hmem : v' θ ∈ Poly5G e0_hi d_min := poly5G_update_mem he_hi hd_lo hd_hi hv k (rodrigues (v (k
    + 4)) θ (v k))
    (by rw [norm_rodrigues hu_ne]; exact hv.1 k) ⟨he_gt2'.le, le_trans he_lt.le (hv.2.1 k).2⟩
    (by
      rw [dist_rodrigues_axis hu_ne]
      have h := hv.2.1 (k + 4)
      rwa [f5_41] at h) htdiag htdet htang
  have htau_lt : tau5 (v' θ) < tau5 v := by
    rw [tau5_eq_ear_add_rest_G he_hi hd_lo hmem k, tau5_eq_ear_add_rest_G he_hi hd_lo hv k]
    simp only [v', Function.update_self, Function.update_of_ne (fin5_ne_add k (by decide : (1 : Fin
      5) ≠ 0)).symm,
      Function.update_of_ne (fin5_ne_add k (by decide : (2 : Fin 5) ≠ 0)).symm,
        Function.update_of_ne (fin5_ne_add k (by decide : (3 : Fin 5) ≠ 0)).symm,
      Function.update_of_ne (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0)).symm]
    have htau_swap : ∀ a b c : V3, tauTri a b c = tauTri a c b := fun a b c => by
      rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum,
        dihTri_sym a b c, dihTri_sym b c a, dihTri_sym c a b]
      ring
    suffices hlt : tauTri (rodrigues (v (k + 4)) θ (v k)) (v (k + 4)) (v (k + 1)) < tauTri (v k) (v
      (k + 4)) (v (k + 1)) by rw [htau_swap (rodrigues _ _ _), htau_swap (v k)]; linarith
    unfold tauTri; rw [norm_rodrigues hu_ne, dist_comm (rodrigues (v (k + 4)) θ (v k)) (v (k + 4)),
      dist_rodrigues_axis hu_ne, dist_comm (v (k + 4)) (v k)]
    have h301 : 3.01 ≤ dist (v (k + 4)) (v (k + 1)) := by have h := (hdiag (k + 4)).le; rwa [f5_42]
      at h
    have he4 : 2 ≤ dist (v k) (v (k + 4)) ∧ dist (v k) (v (k + 4)) ≤ 3.01 := by
      have h := hv.2.1 (k + 4)
      rw [f5_41, dist_comm] at h
      exact ⟨h.1, le_trans h.2 (edgeHi5_le he_hi (k + 4))⟩
    have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
    exact h_mono ‖v k‖ ‖v (k + 4)‖ ‖v (k + 1)‖ (dist (v (k + 4)) (v (k + 1))) (dist (v k) (v (k +
      1))) (dist (rodrigues (v (k + 4)) θ (v k)) (v (k + 1))) (dist (v k) (v (k + 4)))
      (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 4)).1 (hv.1 (k + 4)).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2 h301
        he_gt2'.le he_lt (le_trans (hv.2.1 k).2 (edgeHi5_le he_hi k)) he4.1 he4.2
      (by
        rcases poly5G_adj_edges_pro he_hi hv k with ⟨_, h4⟩ | ⟨_, h1⟩
        · exact Or.inr (by rw [dist_comm]; exact h4)
        · exact Or.inl h1)
      (by unfold deltaY; simp only [hsq]; rw [← norm_rodrigues hu_ne θ (v k), dist_comm (v k) (v (k
        + 4)), ← dist_rodrigues_axis hu_ne θ (v k), dist_comm (v (k + 4)) (rodrigues (v (k + 4)) θ
        (v k)), ← four_det3_sq_eq_deltaX]; positivity)
      (by unfold deltaY; simp only [hsq, ← four_det3_sq_eq_deltaX]; positivity)
  linarith [hmin (v' θ) hmem]

/-! ## 5. MASTER VARIATIONAL DICHOTOMY THEOREM (`poly5G_lexMin_dichotomy`) -/

private lemma poly5G_forward_step {e0_hi d_min : ℝ} (he_lo : 2.52 ≤ e0_hi) (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01) (h_mono : TaumMonoY5)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hmin : ∀ w ∈ Poly5G e0_hi d_min, tau5 v ≤ tau5 w)
    (hlex : ∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w)
    (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)))
    (m : Fin 5) (hm0 : m ≠ 0) (hm4 : dist (v (m + 4)) (v m) = 2) :
    dist (v m) (v (m + 1)) = 2 := by
  by_contra hne1
  have hm1_gt : 2 < dist (v m) (v (m + 1)) := lt_of_le_of_ne (hv.2.1 m).1 (Ne.symm hne1)
  have hm_ub : dist (v m) (v (m + 1)) ≤ 2.52 := by
    have h := (hv.2.1 m).2; unfold edgeHi5 at h; simpa [hm0] using h
  have hm_lt : poly5Angle v m < Real.pi := lt_of_le_of_ne (hv.2.2.2.2 m) fun hflat =>
    hne1 ((flat_vertex_edges_eq_or_gt he_lo he_hi hd_lo hd_hi hv hlex hdiag m hflat).mp hm4)
  by_cases hm1_flat : poly5Angle v (m + 1) = Real.pi
  · have hm1_next_gt : 2 < dist (v (m + 1)) (v (m + 1 + 1)) :=
      lt_of_le_of_ne (hv.2.1 (m + 1)).1 fun heq => by
        have := (flat_vertex_edges_eq_or_gt he_lo he_hi hd_lo hd_hi hv hlex hdiag (m + 1)
          hm1_flat).mpr heq.symm
        rw [f5_14] at this; exact hne1 this
    have hnorm_m1 := norm_eq_two_of_both_edges_gt_two he_hi hd_lo hd_hi hv hmin hdiag (m + 1)
      hm1_next_gt
      (by rw [f5_14]; exact hm1_gt)
    have hm_obt : Real.pi / 2 < poly5Angle v m := by
      rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv m]; unfold dihTri
      exact dihY_gt_pi_div_two_of_deltaX4_neg
        (deltaX4_neg_of_y2_y5_eq2 (hv.1 m).1 (hv.1 m).2 hnorm_m1 (hv.1 (m + 4)).1 (hv.1 (m + 4)).2
          (by have h := (hdiag (m + 4)).le; rw [f5_42, dist_comm] at h; exact h)
          (by rw [dist_comm]; exact hm4) (hv.2.1 m).1 hm_ub)
    exact hne1 (rodrigues_shrink_edge_eq_two he_hi hd_lo hd_hi h_mono hv hmin hdiag m hm_lt (Or.inr
      hm_obt))
  · exact hne1 (rodrigues_shrink_edge_eq_two he_hi hd_lo hd_hi h_mono hv hmin hdiag m hm_lt
      (Or.inl (lt_of_le_of_ne (hv.2.2.2.2 (m + 1)) hm1_flat)))

/-- **MASTER VARIATIONAL REDUCTION FOR `Poly5G e0_hi d_min`** (`2.52 ≤ e0_hi ≤ 3.01`, `2 ≤ d_min ≤
3.01`). -/
theorem poly5G_lexMin_dichotomy {e0_hi d_min : ℝ} (he_lo : 2.52 ≤ e0_hi) (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hmin : ∀ w ∈ Poly5G e0_hi d_min, tau5 v ≤ tau5 w)
    (hlex : ∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w)
    (htau : tau5 v < 1.40) :
    (∃ i : Fin 5, dist (v i) (v (i + 2)) ≤ 3.01) ∨
    (∀ i : Fin 5, dist (v i) (v (i + 1)) = 2 ∧ 3.01 < dist (v i) (v (i + 2))) := by
  by_cases hex_diag : ∃ i : Fin 5, dist (v i) (v (i + 2)) ≤ 3.01
  · exact Or.inl hex_diag
  · right; have hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)) := fun i => lt_of_not_ge (fun h
    => hex_diag ⟨i, h⟩)
    have hex_eq2 : ∃ i : Fin 5, dist (v i) (v (i + 1)) = 2 := by
      by_contra hnone
      have hall_gt : ∀ i : Fin 5, 2 < dist (v i) (v (i + 1)) := fun i => lt_of_le_of_ne (hv.2.1 i).1
        (fun h => hnone ⟨i, h.symm⟩)
      have hall_norm2 : ∀ i : Fin 5, ‖v i‖ = 2 := fun i => norm_eq_two_of_both_edges_gt_two he_hi
        hd_lo hd_hi hv hmin hdiag i (hall_gt i) (by have h := hall_gt (i + 4); rwa [f5_41] at h)
      obtain ⟨k, hk_lt⟩ := exists_angle_lt_pi he_hi hd_lo hv htau
      have hk_obt : Real.pi / 2 < poly5Angle v k := by
        rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k]; unfold dihTri
        have h301 : 3.01 ≤ dist (v (k + 1)) (v (k + 4)) := by have h := (hdiag (k + 4)).le; rwa
          [f5_42, dist_comm] at h
        have he4_lo : 2 ≤ dist (v k) (v (k + 4)) := by have h := (hv.2.1 (k + 4)).1; rwa [f5_41,
          dist_comm] at h
        rcases poly5G_adj_edges_pro he_hi hv k with ⟨h1_ub, h4_ub⟩ | ⟨h4_ub, h1_ub⟩
        · exact dihY_gt_pi_div_two_of_deltaX4_neg (deltaX4_neg_of_y2_y3_eq2_pro_sym (hv.1 k).1 (hv.1
          k).2 (hall_norm2 (k + 1)) (hall_norm2 (k + 4)) h301 he4_lo (by rw [dist_comm]; exact
          h4_ub) (hv.2.1 k).1 h1_ub)
        · exact dihY_gt_pi_div_two_of_deltaX4_neg (deltaX4_neg_of_y2_y3_eq2_pro (hv.1 k).1 (hv.1
          k).2 (hall_norm2 (k + 1)) (hall_norm2 (k + 4)) h301 he4_lo (by rw [dist_comm]; exact
          h4_ub) (hv.2.1 k).1 h1_ub)
      linarith [hall_gt k, rodrigues_shrink_edge_eq_two he_hi hd_lo hd_hi h_mono hv hmin hdiag k
        hk_lt (Or.inr hk_obt)]
    have hfwd := poly5G_forward_step he_lo he_hi hd_lo hd_hi h_mono hv hmin hlex hdiag
    have hbwd : ∀ m : Fin 5, m ≠ 0 → dist (v (m + 1)) (v (m + 2)) = 2 → dist (v m) (v (m + 1)) = 2
      := fun m hm0 hnext => by
      let r : Fin 5 := 1 - (m + 1)
      have hres := poly5G_forward_step he_lo he_hi hd_lo hd_hi h_mono (revPoly5_mem hv)
        (fun w hw => by rw [revPoly5_tau5]; exact hmin w hw) (fun w hw hweq => by
          rw [revPoly5_tau5] at hweq
          rw [revPoly5_bbIndex5]
          exact hlex w hw hweq)
        (fun i => by
          unfold revPoly5
          rw [dist_reflectZ, dist_comm]
          have := hdiag ((1 : Fin 5) - (i + 2))
          rwa [show (1 : Fin 5) - (i + 2) + 2 = 1 - i by fin_cases i <;> decide] at this)
        r (by revert hm0; dsimp only [r]; fin_cases m <;> decide)
        (by
          unfold revPoly5
          rw [dist_reflectZ, dist_comm,
            show (1 : Fin 5) - r = m + 1 by dsimp only [r]; fin_cases m <;> decide,
            show (1 : Fin 5) - (r + 4) = m + 2 by dsimp only [r]; fin_cases m <;> decide]
          exact hnext)
      unfold revPoly5 at hres
      rw [dist_reflectZ, dist_comm,
        show (1 : Fin 5) - (r + 1) = m by dsimp only [r]; fin_cases m <;> decide,
        show (1 : Fin 5) - r = m + 1 by dsimp only [r]; fin_cases m <;> decide] at hres
      exact hres
    have h1234 : dist (v 1) (v 2) = 2 ∧ dist (v 2) (v 3) = 2 ∧ dist (v 3) (v 4) = 2 ∧ dist (v 4) (v
      0) = 2 := by
      obtain ⟨j, hj⟩ := hex_eq2; fin_cases j
      · have h1 := hfwd 1 (by decide) hj; have h2 := hfwd 2 (by decide) h1; have h3 := hfwd 3 (by
        decide) h2; exact ⟨h1, h2, h3, hfwd 4 (by decide) h3⟩
      · have h2 := hfwd 2 (by decide) hj; have h3 := hfwd 3 (by decide) h2; exact ⟨hj, h2, h3, hfwd
        4 (by decide) h3⟩
      · have h3 := hfwd 3 (by decide) hj; exact ⟨hbwd 1 (by decide) hj, hj, h3, hfwd 4 (by decide)
        h3⟩
      · have h2 := hbwd 2 (by decide) hj; exact ⟨hbwd 1 (by decide) h2, h2, hj, hfwd 4 (by decide)
        hj⟩
      · have h3 := hbwd 3 (by decide) hj; have h2 := hbwd 2 (by decide) h3; exact ⟨hbwd 1 (by
        decide) h2, h2, h3, hj⟩
    have he0 : dist (v 0) (v 1) = 2 := by
      by_contra hne0
      exact hne0 (rodrigues_shrink_edge_eq_two he_hi hd_lo hd_hi h_mono hv hmin hdiag 0
        (lt_of_le_of_ne (hv.2.2.2.2 0) fun hflat => hne0 ((flat_vertex_edges_eq_or_gt he_lo he_hi
          hd_lo hd_hi hv hlex hdiag 0 hflat).mp h1234.2.2.2))
        (Or.inl (lt_of_le_of_ne (hv.2.2.2.2 1) fun hflat => hne0 ((flat_vertex_edges_eq_or_gt he_lo
          he_hi hd_lo hd_hi hv hlex hdiag 1 hflat).mpr (by simpa using h1234.1)))))
    intro i
    refine ⟨?_, hdiag i⟩
    fin_cases i
    · exact he0
    · exact h1234.1
    · exact h1234.2.1
    · exact h1234.2.2.1
    · exact h1234.2.2.2

/-- **Specialization for standard 5-gons (`Poly5 d_min = Poly5G 2.52 d_min`)**. -/
theorem poly5_lexMin_dichotomy {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 5 → V3} (hv : v ∈ Poly5 d_min)
    (hmin : ∀ w ∈ Poly5 d_min, tau5 v ≤ tau5 w)
    (hlex : ∀ w ∈ Poly5 d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w)
    (htau : tau5 v < 1.40) :
    (∃ i : Fin 5, dist (v i) (v (i + 2)) ≤ 3.01) ∨
    (∀ i : Fin 5, dist (v i) (v (i + 1)) = 2 ∧ 3.01 < dist (v i) (v (i + 2))) :=
  poly5G_lexMin_dichotomy (le_refl 2.52) (by norm_num) hd_lo hd_hi h_mono hv hmin hlex htau

end Kepler.Text.Local.PentHexDirect
