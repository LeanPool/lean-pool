/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepGood

import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepCrude
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scales for Dauvergne–Zhang Proposition 3.11

With `T = -log r`: the error is `e = T¹⁰ e^{-T/3}`, the mesh `w = T¹⁰ e^{-2T/3}`, the localization
radius `Q = T³`, the drift cutoff `D = T⁴`. For large `T`:
* `eventually_branch_scales`: the side conditions of the one-cell bound hold;
* `eventually_branch_sum`: the union bound over the grid is below `e^{-(2/3 + δ/6) T}`;
* `eventually_branch_localized`: on the good growth and shape events, near maximizers of `h + f`
  lie in `[-Q, Q]` (DZ Lemma 4.1, deterministic part).
-/

public section

open Filter Set
open scoped Topology

namespace KPZIdentification.DZ.Branching

/-- The error `log¹⁰(r) r^{1/3}` at `r = e^{-T}`. -/
@[expose] noncomputable def scaleErr (T : ℝ) : ℝ := T ^ 10 * Real.exp (-(T / 3))

/-- The mesh `log¹⁰(r) r^{2/3}` at `r = e^{-T}`. -/
@[expose] noncomputable def scaleMesh (T : ℝ) : ℝ := T ^ 10 * Real.exp (-(2 * T / 3))

private theorem tendsto_pow_exp (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun T : ℝ => T ^ n * Real.exp (-(b * T))) atTop (𝓝 0) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k := n) hb).tendsto_div_nhds_zero
  refine h.congr fun T => ?_
  rw [Real.exp_neg, div_eq_mul_inv]

private theorem eventually_pow_exp (n : ℕ) {b η : ℝ} (hb : 0 < b) (hη : 0 < η) (A : ℝ) :
    ∀ᶠ T : ℝ in atTop, A * (T ^ n * Real.exp (-(b * T))) < η := by
  have h := (tendsto_pow_exp n hb).const_mul A
  rw [mul_zero] at h
  exact h.eventually_lt_const hη

private theorem eventually_gauss {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (A : ℝ) :
    ∀ᶠ T : ℝ in atTop, A * (Real.exp (-(c * T ^ 2)) * Real.exp (2 * T)) < η := by
  have h1 : Tendsto (fun T : ℝ => T * (c * T - 2)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hc))
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hη] with T hT
  rw [← Real.exp_add, show -(c * T ^ 2) + 2 * T = -(T * (c * T - 2)) by ring]
  exact hT

/-- The side conditions of the one-cell bound. -/
theorem eventually_branch_scales (κ Y : ℝ) (hκ : 0 ≤ κ) (hY : 0 ≤ Y) : ∀ᶠ T : ℝ in atTop,
    1 < T ∧ 6 * scaleErr T < 1 ∧ T ^ 4 < (6 * scaleErr T) ^ (-(1 / 4 : ℝ)) ∧ Y ≤ T ^ 4 ∧
      5 * scaleMesh T ≤ 1 ∧ T ^ 4 * (5 * scaleMesh T) ≤ scaleErr T / 3 ∧
      κ * (T ^ 2 + Y + 2 * T ^ 3) ≤ T ^ 4 := by
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (κ * (3 + Y)), eventually_ge_atTop Y,
    eventually_pow_exp 10 (by norm_num : (0 : ℝ) < 1 / 3) one_pos 6,
    eventually_pow_exp 26 (by norm_num : (0 : ℝ) < 1 / 3) one_pos 6,
    eventually_pow_exp 10 (by norm_num : (0 : ℝ) < 2 / 3) one_pos 5,
    eventually_pow_exp 4 (by norm_num : (0 : ℝ) < 1 / 3) one_pos 15] with T h1 hT1 hT2 k1 k2 k3 k4
  have hT0 : 0 < T := by linarith
  have e1 : Real.exp (-(1 / 3 * T)) = Real.exp (-(T / 3)) := by ring_nf
  have e2 : Real.exp (-(2 / 3 * T)) = Real.exp (-(T / 3)) * Real.exp (-(T / 3)) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(2 * T / 3)) = Real.exp (-(T / 3)) * Real.exp (-(T / 3)) := by
    rw [← Real.exp_add]; ring_nf
  have hE : 0 < Real.exp (-(T / 3)) := Real.exp_pos _
  rw [e1] at k1 k2 k4
  rw [e2] at k3
  have hT4 : T ≤ T ^ 4 := le_self_pow₀ h1.le (by norm_num)
  have herr : 0 < 6 * scaleErr T := by unfold scaleErr; positivity
  refine ⟨h1, by unfold scaleErr; exact k1, ?_, hT2.trans hT4, ?_, ?_, ?_⟩
  · have hprod : (T ^ 4) ^ 4 * (6 * scaleErr T) < 1 := by
      unfold scaleErr
      calc _ = 6 * (T ^ 26 * Real.exp (-(T / 3))) := by ring
        _ < 1 := k2
    have hlt : (T ^ 4) ^ 4 < (6 * scaleErr T)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) herr, ← one_div, lt_div_iff₀ (by positivity), mul_comm]
      exact hprod
    have hr := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (T ^ 4) 4, ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    rw [Real.rpow_neg herr.le, ← Real.inv_rpow herr.le]
    convert hr using 2
    rw [mul_inv, mul_comm, one_div]
  · unfold scaleMesh
    rw [e3]
    exact k3.le
  · unfold scaleMesh scaleErr
    rw [e3]
    have h := mul_le_mul_of_nonneg_left k4.le (by positivity : 0 ≤ T ^ 10 * Real.exp (-(T / 3)) / 3)
    calc _ = T ^ 10 * Real.exp (-(T / 3)) / 3 * (15 * (T ^ 4 * Real.exp (-(T / 3)))) := by ring
      _ ≤ _ := h
      _ = _ := mul_one _
  · have hT23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ h1.le (by norm_num)
    have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ h1.le
    have hY3 : Y ≤ Y * T ^ 3 := le_mul_of_one_le_right hY hT3
    calc κ * (T ^ 2 + Y + 2 * T ^ 3) ≤ κ * ((3 + Y) * T ^ 3) := by gcongr; linarith
      _ = κ * (3 + Y) * T ^ 3 := by ring
      _ ≤ T * T ^ 3 := by gcongr
      _ = T ^ 4 := by ring

/-- **The union bound.** The number of cells times the one-cell bound, plus the localization
error, is below `e^{-(2/3 + δ/6) T}`. -/
theorem eventually_branch_sum {δ c K C₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c)
    (hc1 : c ≤ 1 / 45) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∀ᶠ T : ℝ in atTop,
      ((⌊2 * T ^ 3 / scaleMesh T + 2⌋₊ + 1 : ℕ) : ℝ) *
        ((2 + 2 * K) * (4 * Real.exp (-(scaleErr T ^ 2 / (9 * (5 * scaleMesh T))))) +
          4 * K * (C * Real.exp (-(c * T ^ 2))) + K * (6 * scaleErr T) ^ 100 +
            K * C₀ * ((6 * scaleErr T) ^ 4 * (6 * scaleErr T) ^ δ * (T ^ 4) ^ 4)) +
        L * Real.exp (-(c * T ^ 2)) < Real.exp (-((2 / 3 + δ / 6) * T)) := by
  set A := (2 + 2 * K) * 4 + 4 * K * C
  have hA : 0 ≤ A := by positivity
  filter_upwards [eventually_gt_atTop 1, eventually_gauss hc (by norm_num : (0 : ℝ) < 1 / 3)
      (5 * A + L), eventually_pow_exp 1000 one_pos (by norm_num : (0 : ℝ) < 1 / 3)
      (5 * (K * 6 ^ 100)),
    eventually_pow_exp 66 (by positivity : 0 < δ / 6) (by norm_num : (0 : ℝ) < 1 / 3)
      (5 * (K * C₀ * 6 ^ 5))] with T h1 g1 g2 g3
  have hT0 : 0 < T := by linarith
  set E := Real.exp (-(c * T ^ 2))
  have hE : 0 < E := Real.exp_pos _
  set X := Real.exp (-((2 / 3 + δ / 6) * T))
  have hX : 0 < X := Real.exp_pos _
  set F := Real.exp (2 * T / 3)
  have hF : 1 ≤ F := Real.one_le_exp (by positivity)
  have hT10 : 1 ≤ T ^ 10 := one_le_pow₀ h1.le
  have hserr : 0 < scaleErr T := by unfold scaleErr; positivity
  -- The number of cells.
  have hN : ((⌊2 * T ^ 3 / scaleMesh T + 2⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * F := by
    have hm : 0 < scaleMesh T := by unfold scaleMesh; positivity
    have h := Nat.floor_le (by positivity : 0 ≤ 2 * T ^ 3 / scaleMesh T + 2)
    have h2 : 2 * T ^ 3 / scaleMesh T ≤ 2 * F := by
      rw [div_le_iff₀ hm]
      have e : F * scaleMesh T = T ^ 10 := by
        unfold scaleMesh
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [mul_assoc, e]
      have := pow_le_pow_right₀ h1.le (by norm_num : 3 ≤ 10)
      linarith
    push_cast
    linarith
  -- The oscillation term.
  have hosc : Real.exp (-(scaleErr T ^ 2 / (9 * (5 * scaleMesh T)))) ≤ E := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have e : scaleErr T ^ 2 / (9 * (5 * scaleMesh T)) = T ^ 10 / 45 := by
      unfold scaleErr scaleMesh
      have e3 : Real.exp (-(2 * T / 3)) = Real.exp (-(T / 3)) ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [e3]
      field_simp
      ring
    rw [e]
    have := pow_le_pow_right₀ h1.le (by norm_num : 2 ≤ 10)
    nlinarith [sq_nonneg T]
  -- The two power terms.
  have h100 : (6 * scaleErr T) ^ 100 = 6 ^ 100 * (T ^ 1000 * Real.exp (-(100 * T / 3))) := by
    unfold scaleErr
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
    congr 3
    push_cast
    ring
  have hmain : (6 * scaleErr T) ^ 4 * (6 * scaleErr T) ^ δ * (T ^ 4) ^ 4 ≤
      6 ^ 5 * (T ^ 66 * Real.exp (-(4 * T / 3 + δ * T / 3))) := by
    have e4 : (6 * scaleErr T) ^ 4 = 6 ^ 4 * (T ^ 40 * Real.exp (-(4 * T / 3))) := by
      unfold scaleErr
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
      congr 3
      push_cast
      ring
    have eδ : (6 * scaleErr T) ^ δ ≤ 6 * T ^ 10 * Real.exp (-(δ * T / 3)) := by
      unfold scaleErr
      rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      refine mul_le_mul ?_ (le_of_eq (by ring_nf)) (Real.exp_pos _).le (by positivity)
      calc (6 * T ^ 10) ^ δ ≤ (6 * T ^ 10) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hδ1
        _ = 6 * T ^ 10 := Real.rpow_one _
    calc _ ≤ 6 ^ 4 * (T ^ 40 * Real.exp (-(4 * T / 3))) *
          (6 * T ^ 10 * Real.exp (-(δ * T / 3))) * (T ^ 4) ^ 4 := by rw [e4]; gcongr
      _ = 6 ^ 5 * (T ^ 66 * (Real.exp (-(4 * T / 3)) * Real.exp (-(δ * T / 3)))) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  -- Comparison with the target, term by term.
  have hδT : δ * T ≤ T := mul_le_of_le_one_left hT0.le hδ1
  have hδT0 : 0 < δ * T := by positivity
  have t1 : F * E ≤ E * Real.exp (2 * T) * X := by
    rw [mul_comm F E, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE.le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have t2 : F * Real.exp (-(100 * T / 3)) ≤ Real.exp (-(1 * T)) * X := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have t3 : F * Real.exp (-(4 * T / 3 + δ * T / 3)) = Real.exp (-(δ / 6 * T)) * X := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hEF : E ≤ F * E := le_mul_of_one_le_left hE.le hF
  calc _ ≤ 5 * F * ((2 + 2 * K) * (4 * E) + 4 * K * (C * E) +
          K * (6 ^ 100 * (T ^ 1000 * Real.exp (-(100 * T / 3)))) +
          K * C₀ * (6 ^ 5 * (T ^ 66 * Real.exp (-(4 * T / 3 + δ * T / 3))))) + L * (F * E) := by
        rw [h100]
        gcongr
    _ = (5 * A + L) * (F * E) +
          5 * (K * 6 ^ 100) * (T ^ 1000 * (F * Real.exp (-(100 * T / 3)))) +
          5 * (K * C₀ * 6 ^ 5) * (T ^ 66 * (F * Real.exp (-(4 * T / 3 + δ * T / 3)))) := by
        simp only [A]; ring
    _ ≤ (5 * A + L) * (E * Real.exp (2 * T) * X) +
          5 * (K * 6 ^ 100) * (T ^ 1000 * (Real.exp (-(1 * T)) * X)) +
          5 * (K * C₀ * 6 ^ 5) * (T ^ 66 * (Real.exp (-(δ / 6 * T)) * X)) := by
        rw [t3]
        gcongr
    _ = ((5 * A + L) * (E * Real.exp (2 * T)) +
          5 * (K * 6 ^ 100) * (T ^ 1000 * Real.exp (-(1 * T))) +
          5 * (K * C₀ * 6 ^ 5) * (T ^ 66 * Real.exp (-(δ / 6 * T)))) * X := by ring
    _ < 1 * X := mul_lt_mul_of_pos_right (by linarith) hX
    _ = X := one_mul X

/-- **Localization** (DZ Lemma 4.1, deterministic part). -/
theorem eventually_branch_localized {θ : ℝ} (hθ : 0 < θ) (α Y : ℝ) (hα : 0 ≤ α) (hY : 0 ≤ Y) :
    ∀ᶠ T : ℝ in atTop, ∀ (h f : C(ℝ, ℝ)) (t y : ℝ), 0 ≤ t → t ≤ 1 - θ → |y| ≤ Y → h 0 = 0 →
      (∀ x, h x ≤ α * |x| + T ^ 2) → TailStepColGood (T ^ 2) t y f →
        BddAbove (range fun x => h x + f x) ∧
          ∀ x, T ^ 3 ≤ |x| → h x + f x + scaleErr T < h 0 + f 0 := by
  set G := α + 16 + (273 + 32 * Y + Y ^ 2 + Y ^ 2 / θ + 1)
  have hG : 0 ≤ G := by positivity
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (2 * G),
    eventually_branch_scales 0 0 le_rfl le_rfl] with T h1 hTG hsc h f t y ht0 htθ hy h0 hh hf
  have he : scaleErr T < 1 := by linarith [hsc.2.1, (by unfold scaleErr; positivity :
    0 ≤ scaleErr T)]
  have hd : 0 < 1 - t := by linarith
  have hd1 : 1 - t ≤ 1 := by linarith
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  have hy2 : y ^ 2 ≤ Y ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hTy : T ^ 2 * |y| ≤ T ^ 2 * Y := mul_le_mul_of_nonneg_left hy hT2
  have hup : ∀ x, h x + f x ≤ (α + 16 * T ^ 2) * |x| - |x| ^ 2 / 2 +
      (T ^ 2 * (137 + 16 * Y) + Y ^ 2) := by
    intro x
    have k1 := tailStep_upper_of_abs_le hd hd1 (by positivity : 0 ≤ |x| + |y|) hT2 (hf x)
    have k2 := hh x
    have k3 : |x| ^ 2 ≤ 2 * (x - y) ^ 2 + 2 * y ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (x - 2 * y)]
    nlinarith
  constructor
  · refine ⟨(α + 16 * T ^ 2) ^ 2 / 2 + (T ^ 2 * (137 + 16 * Y) + Y ^ 2), ?_⟩
    rintro _ ⟨x, rfl⟩
    have := hup x
    dsimp only
    nlinarith [sq_nonneg (|x| - (α + 16 * T ^ 2))]
  · intro x hx
    have k0 := (abs_le.1 (hf 0)).1
    have k4 := mul_le_mul_of_nonneg_left
      (tailStepErr_le_lin hd hd1 (by positivity : 0 ≤ |(0 : ℝ)| + |y|)) hT2
    have k5 : (0 - y) ^ 2 / (1 - t) ≤ Y ^ 2 / θ := by
      rw [zero_sub, neg_sq]
      exact div_le_div₀ (sq_nonneg Y) hy2 hθ (by linarith)
    rw [abs_zero, zero_add] at k4 k0
    have hlow : -(Y ^ 2 / θ) - T ^ 2 * (136 + 16 * Y) ≤ f 0 := by nlinarith
    have hT31 : 1 ≤ T ^ 3 := one_le_pow₀ h1.le
    have hT21 : 1 ≤ T ^ 2 := one_le_pow₀ h1.le
    have hx1 : 1 ≤ |x| := hT31.trans hx
    have hTx : 1 ≤ T ^ 2 * |x| := one_le_mul_of_one_le_of_one_le hT21 hx1
    have hTx2 : T ^ 2 ≤ T ^ 2 * |x| := le_mul_of_one_le_right hT2 hx1
    have hαx : α * |x| ≤ α * (T ^ 2 * |x|) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg x) hT21) hα
    have hrhs : (α + 16 * T ^ 2) * |x| + (T ^ 2 * (137 + 16 * Y) + Y ^ 2) + (Y ^ 2 / θ +
        T ^ 2 * (136 + 16 * Y)) + 1 ≤ G * (T ^ 2 * |x|) := by
      have a1 : T ^ 2 * (273 + 32 * Y) ≤ (T ^ 2 * |x|) * (273 + 32 * Y) := by gcongr
      have a2 : (Y ^ 2 + Y ^ 2 / θ + 1) * 1 ≤ (Y ^ 2 + Y ^ 2 / θ + 1) * (T ^ 2 * |x|) := by gcongr
      calc _ = α * |x| + 16 * (T ^ 2 * |x|) + T ^ 2 * (273 + 32 * Y) +
            (Y ^ 2 + Y ^ 2 / θ + 1) * 1 := by ring
        _ ≤ α * (T ^ 2 * |x|) + 16 * (T ^ 2 * |x|) + (T ^ 2 * |x|) * (273 + 32 * Y) +
            (Y ^ 2 + Y ^ 2 / θ + 1) * (T ^ 2 * |x|) := by linarith
        _ = _ := by simp only [G]; ring
    have hlhs : G * (T ^ 2 * |x|) < |x| ^ 2 / 2 := by
      have b1 : T ^ 3 * |x| ≤ |x| * |x| := mul_le_mul_of_nonneg_right hx (abs_nonneg x)
      have b2 : 2 * G * (T ^ 2 * |x|) < T * (T ^ 2 * |x|) :=
        mul_lt_mul_of_pos_right hTG (by linarith)
      nlinarith
    have := hup x
    rw [h0]
    linarith

end KPZIdentification.DZ.Branching

end
