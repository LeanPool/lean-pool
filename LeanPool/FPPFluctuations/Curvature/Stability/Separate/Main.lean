/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Bands
import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Avoid
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith

/-! Conditional separation of near-minimizing visits in the middle half, pl:2857–2875. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology

private theorem separate_pow_exponent {H : ℝ} (hH : 1 ≤ H) {p q : ℕ} (h : p ≤ q) :
    H ^ p ≤ H ^ q := pow_le_pow_right₀ hH h

private theorem separate_sqrt_upper {x y : ℝ} (hx : x ≤ y ^ 2) (hy : 0 ≤ y) :
    Real.sqrt x ≤ y := by simpa only [Real.sqrt_sq hy] using Real.sqrt_le_sqrt hx

private theorem separate_width_ratio {H c Q Qs : ℝ} (h80 : 80 ≤ H) (hQ₀ : 0 < Q)
    (hQs₀ : 0 < Qs) (hcH₁ : 1 ≤ c * H)
    (hqlo : c * H ^ (4 : ℕ) * Qs ≤ Q) (hqhi : Q ≤ 2 * H ^ (20 : ℕ) * Qs) :
    let R := Q ^ 2 / (10 * H * Qs ^ 2)
    1 ≤ R ∧ R ≤ H ^ (40 : ℕ) := by
  intro R
  have hH₁ : 1 ≤ H := by linarith only [h80]
  have hH₀ := zero_lt_one.trans_le hH₁
  have hRlo : 1 ≤ R := by
    have hc' : c * H ^ (4 : ℕ) ≤ Q / Qs := (le_div_iff₀ hQs₀).mpr hqlo
    have hq : 10 * H ≤ (Q / Qs) ^ 2 := by
      have hh : H ^ (3 : ℕ) ≤ c * H ^ (4 : ℕ) := by
        calc
          _ ≤ (c * H) * H ^ (3 : ℕ) := by nlinarith only [hcH₁, pow_nonneg hH₀.le 3]
          _ = _ := by ring
      calc
        _ ≤ H ^ (6 : ℕ) := by
          have hp := separate_pow_exponent hH₁ (show 2 ≤ 6 by decide)
          nlinarith only [hp, h80, hH₀]
        _ = (H ^ (3 : ℕ)) ^ 2 := by ring
        _ ≤ _ := by gcongr; exact hh.trans hc'
    dsimp only [R]
    rw [le_div_iff₀ (by positivity), one_mul]
    rwa [div_pow, le_div_iff₀ (by positivity)] at hq
  have hRhi : R ≤ H ^ (40 : ℕ) := by
    dsimp only [R]
    rw [div_le_iff₀ (by positivity)]
    calc
      Q ^ 2 ≤ (2 * H ^ (20 : ℕ) * Qs) ^ 2 := by gcongr
      _ = 4 * H ^ (40 : ℕ) * Qs ^ 2 := by ring
      _ ≤ H ^ (40 : ℕ) * (10 * H * Qs ^ 2) := by
        have hh : 4 ≤ 10 * H := by linarith only [h80]
        calc
          _ = H ^ (40 : ℕ) * (4 * Qs ^ 2) := by ring
          _ ≤ _ := by gcongr
  exact ⟨hRlo, hRhi⟩

/-- The statement assumed as `growth` in `separate_scales`. -/
private abbrev SeparateScalesGrowth (μ : PtNorm 1) (c : ℝ) : Prop :=
    ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The conclusion of `separate_scales`. -/
private abbrev SeparateScalesConclusion (μ : PtNorm 1) (C C₀ A γ d j₁ j₂ : ℝ) (m₀ : ℕ) : Prop :=
    ∃ D L : ℕ, ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ H : ℝ, H₀ ≤ H →
      ∀ n : ℕ, H ^ L ≤ (n : ℝ) → ∀ lam : ℝ, lam ≤ H ^ (-(L : ℝ)) →
      let M := ⌈H ^ (40 : ℕ)⌉₊
      let m := ⌈H ^ D⌉₊
      let s := n / M
      let N := ⌈100 * C * H ^ (2 : ℕ)⌉₊ + 1
      let Q := scaleR μ n t
      let Qs := scaleR μ s t
      let W := scaleW μ n t
      let R := W / (10 * H * scaleW μ s t)
      let d₀ := Qs / (20 * Real.sqrt m)
      0 < (n : ℝ) ∧ 0 < (M : ℝ) ∧ 0 < s ∧ (n : ℝ) / (2 * M) ≤ s ∧ (s : ℝ) ≤ n / M ∧
      1 / 4 + 1 / (M : ℝ) < j₁ ∧ j₂ < 3 / 4 - 1 / (M : ℝ) ∧
      1 ≤ H ∧ 0 < W ∧ m₀ ≤ m ∧ C₀ * m ≤ s ∧
      1 ≤ R ∧ R ≤ (m : ℝ) ^ γ ∧ C * H * Q ≤ R * Qs ∧ 0 < d₀ ∧ lam * Q ≤ d₀ ∧
      C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * W ≤ W / (100 * H) ∧
      ((2 * M * (2 * N + 1) : ℕ) : ℝ) * (A * (m : ℝ) ^ (-γ)) ≤ H ^ (-d)

/-- The proof of `separate_scales`, stated with names for its long hypotheses and its conclusion.
-/
private theorem separate_scales_core (μ : PtNorm 1) {c : ℝ} (hc : 0 < c)
    (growth : SeparateScalesGrowth μ c) {C C₀ A γ d j₁ j₂ : ℝ} (hC : 0 < C) (hC₀ : 0 < C₀)
    (hA : 0 < A) (hγ : 0 < γ) (hd : 0 < d) (hj₁ : 1 / 4 < j₁) (hj₂ : j₂ < 3 / 4) (m₀ : ℕ) :
    SeparateScalesConclusion μ C C₀ A γ d j₁ j₂ m₀ := by
  unfold SeparateScalesConclusion
  obtain ⟨D, hD⟩ := exists_nat_gt ((43 + d) / γ)
  have hDγ := (div_lt_iff₀ hγ).mp hD
  have hD₁ : 1 ≤ D := by
    by_contra! h
    interval_cases D
    norm_num at hDγ
    linarith only [hDγ, hd]
  refine ⟨D, D + 41, max 80 (max (8 * C₀) (max (10 * C / c) (max (1 / c) (max (100 * C)
    (max (m₀ : ℝ) (max (4 * (200 * C + 5) * A)
      (max (2 / (j₁ - 1 / 4)) (2 / (3 / 4 - j₂))))))))), le_trans (by norm_num) (le_max_left _ _),
        ?_⟩
  intro t ht H hH n hn lam hlam M m s N Q Qs W R d₀
  simp only [max_le_iff] at hH
  obtain ⟨h80, hC₀H, hcH, hcinvH, hCH, hmH, hAH, hj₁H, hj₂H⟩ := hH
  have hH₁ : 1 ≤ H := by linarith only [h80]
  have hH₀ : 0 < H := zero_lt_one.trans_le hH₁
  have hH40 : H ≤ H ^ (40 : ℕ) := by
    simpa only [pow_one] using separate_pow_exponent hH₁ (show 1 ≤ 40 by decide)
  have hHD : H ≤ H ^ D := by simpa only [pow_one] using separate_pow_exponent hH₁ hD₁
  have hMlo : H ^ (40 : ℕ) ≤ (M : ℝ) := Nat.le_ceil _
  have hMhi : (M : ℝ) ≤ 2 * H ^ (40 : ℕ) := by
    have hh := Nat.ceil_lt_add_one (a := H ^ (40 : ℕ)) (by positivity)
    linarith only [hh, hH40, hH₁]
  have hmlo : H ^ D ≤ (m : ℝ) := Nat.le_ceil _
  have hmhi : (m : ℝ) ≤ 2 * H ^ D := by
    have hh := Nat.ceil_lt_add_one (a := H ^ D) (by positivity)
    linarith only [hh, hHD, hH₁]
  have hm₁ : 1 ≤ (m : ℝ) := hH₁.trans (hHD.trans hmlo)
  have hM₀ : 0 < (M : ℝ) := hH₀.trans_le (hH40.trans hMlo)
  have hn₀ : 0 < (n : ℝ) := (pow_pos hH₀ _).trans_le hn
  have hpow : H ^ (D + 41) = H ^ D * (H * H ^ (40 : ℕ)) := by
    rw [pow_add, show (41 : ℕ) = 1 + 40 by decide, pow_add, pow_one]
  have h2M : 2 * (M : ℝ) ≤ n := by
    have hh : 4 ≤ H ^ D * H := by nlinarith only [hHD, hH₁, h80]
    have hmul := mul_le_mul_of_nonneg_right hh (pow_nonneg hH₀.le 40)
    rw [hpow] at hn
    linarith only [hmul, hn, hMhi]
  have hdiv : 2 ≤ (n : ℝ) / M := (le_div_iff₀ hM₀).mpr h2M
  have hfloor : s = ⌊(n : ℝ) / M⌋₊ := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have hshi : (s : ℝ) ≤ n / M := by
    rw [hfloor]
    exact Nat.floor_le (by positivity)
  have hslo : (n : ℝ) / (2 * M) ≤ s := by
    rw [hfloor]
    have hh := Nat.lt_floor_add_one ((n : ℝ) / M)
    rw [mul_comm (2 : ℝ), ← div_div]
    linarith only [hh, hdiv]
  have hs₁R : 1 ≤ (s : ℝ) := by
    have hh : (1 : ℝ) ≤ n / (2 * M) := by rwa [le_div_iff₀ (by positivity), one_mul]
    exact hh.trans hslo
  have hs₁ : 1 ≤ s := by exact_mod_cast hs₁R
  have hs₀ : 0 < (s : ℝ) := zero_lt_one.trans_le hs₁R
  have hsn : (s : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n M
  have hnM : (M : ℝ) ≤ (n : ℝ) / s := (le_div_iff₀ hs₀).mpr (by
    linarith only [(le_div_iff₀ hM₀).mp hshi])
  have hnM' : (n : ℝ) / s ≤ 2 * M := (div_le_iff₀ hs₀).mpr (by
    simpa only [mul_comm (s : ℝ)] using (div_le_iff₀ (show 0 < 2 * (M : ℝ) by positivity)).mp hslo)
  have h40 : (H ^ (40 : ℕ)) ^ (1 / 10 : ℝ) = H ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast_mul hH₀.le]
    norm_num
  have hratio : H ^ (4 : ℕ) ≤ ((n : ℝ) / s) ^ (1 / 10 : ℝ) := by
    rw [← h40]
    exact Real.rpow_le_rpow (by positivity) (hMlo.trans hnM) (by norm_num)
  obtain ⟨hrlo, hrhi, hQ⟩ := growth t ht s n hs₁R hsn
  have hQs₀ : 0 < Qs := (mul_pos hc (Real.rpow_pos_of_pos hs₀ _)).trans_le
    (growth t ht s s hs₁R le_rfl).2.2
  have hQ₀ : 0 < Q := (mul_pos hc (Real.rpow_pos_of_pos hn₀ _)).trans_le hQ
  have hW : W = Q ^ 2 := rfl
  have hWs : scaleW μ s t = Qs ^ 2 := rfl
  have hW₀ : 0 < W := by rw [hW]; positivity
  have hqlo : c * H ^ (4 : ℕ) * Qs ≤ Q :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hc.le) hQs₀.le).trans hrlo
  have hqhi : Q ≤ 2 * H ^ (20 : ℕ) * Qs := by
    apply hrhi.trans
    gcongr
    apply separate_sqrt_upper _ (by positivity)
    have hh : 2 * (M : ℝ) ≤ 4 * H ^ (40 : ℕ) := by linarith only [hMhi]
    exact hnM'.trans (hh.trans_eq (by ring))
  have hRD : R * (10 * H * Qs ^ 2) = Q ^ 2 := by
    rw [show R = W / (10 * H * scaleW μ s t) from rfl, hWs, hW]
    exact div_mul_cancel₀ _ (by positivity)
  have hRcost : C * H * Q ≤ R * Qs := by
    have hcH' : 10 * C ≤ c * H := (div_le_iff₀ hc).mp hcH |>.trans_eq (mul_comm H c)
    have hh : 10 * C * H ^ 2 ≤ c * H ^ (4 : ℕ) := calc
      _ ≤ c * H * H ^ 2 := by gcongr
      _ = c * H ^ (3 : ℕ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (separate_pow_exponent hH₁ (show 3 ≤ 4 by decide)) hc.le
    have hq : 10 * C * H ^ 2 * Qs ≤ Q := (mul_le_mul_of_nonneg_right hh hQs₀.le).trans hqlo
    have hh' : (C * H * Q) * (10 * H * Qs) ≤ (R * Qs) * (10 * H * Qs) := calc
      _ = (10 * C * H ^ 2 * Qs) * Q := by ring
      _ ≤ Q * Q := mul_le_mul_of_nonneg_right hq hQ₀.le
      _ = _ := by linear_combination -hRD
    exact (mul_le_mul_iff_left₀ (show 0 < 10 * H * Qs by positivity)).mp hh'
  have hcH₁ : 1 ≤ c * H := by
    simpa only [mul_comm H c] using (div_le_iff₀ hc).mp hcinvH
  obtain ⟨hRlo, hRhi⟩ : 1 ≤ R ∧ R ≤ H ^ (40 : ℕ) := by
    change 1 ≤ W / (10 * H * scaleW μ s t) ∧
      W / (10 * H * scaleW μ s t) ≤ H ^ (40 : ℕ)
    rw [hW, hWs]
    exact separate_width_ratio h80 hQ₀ hQs₀ hcH₁ hqlo hqhi
  have hmrpow : H ^ (43 + d) ≤ (m : ℝ) ^ γ := by
    calc
      _ ≤ H ^ ((D : ℝ) * γ) := Real.rpow_le_rpow_of_exponent_le hH₁ hDγ.le
      _ = (H ^ D) ^ γ := Real.rpow_natCast_mul hH₀.le _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hmlo hγ.le
  have hRhi' : R ≤ (m : ℝ) ^ γ := hRhi.trans (by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hH₁ (by push_cast; linarith only [hd])).trans hmrpow)
  have hsC : C₀ * m ≤ s := by
    have hh : (2 * H ^ D * C₀) * (2 * M) ≤ H ^ (D + 41) := by
      rw [hpow]
      calc
        _ ≤ (2 * H ^ D * C₀) * (4 * H ^ (40 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left (by linarith only [hMhi]) (by positivity)
        _ = H ^ D * ((8 * C₀) * H ^ (40 : ℕ)) := by ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ 2 * H ^ D * C₀ := by rw [mul_comm C₀]; gcongr
      _ ≤ n / (2 * M) := (le_div_iff₀ (by positivity)).mpr (hh.trans hn)
      _ ≤ _ := hslo
  have hmSqrt : Real.sqrt m ≤ 2 * H ^ D := by
    apply separate_sqrt_upper _ (by positivity)
    exact hmhi.trans (le_self_pow₀ (by linarith only [hHD, hH₁]) (by decide))
  have hd₀ : 0 < d₀ := by
    dsimp [d₀]
    exact div_pos hQs₀ (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (zero_lt_one.trans_le hm₁)))
  have hlamQ : lam * Q ≤ d₀ := by
    rw [Real.rpow_neg hH₀.le, Real.rpow_natCast] at hlam
    calc
      _ ≤ (H ^ (D + 41))⁻¹ * Q := mul_le_mul_of_nonneg_right hlam hQ₀.le
      _ ≤ (H ^ (D + 41))⁻¹ * (2 * H ^ (20 : ℕ) * Qs) := by gcongr
      _ ≤ d₀ := by
        change _ ≤ Qs / (20 * Real.sqrt m)
        rw [← one_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity)
          (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (zero_lt_one.trans_le hm₁)))]
        have hh : (2 * H ^ (20 : ℕ) * Qs) * (20 * Real.sqrt m) ≤
            Qs * (80 * H ^ (D + 20)) := calc
          _ ≤ (2 * H ^ (20 : ℕ) * Qs) * (20 * (2 * H ^ D)) := by gcongr
          _ = _ := by rw [pow_add]; ring
        apply hh.trans
        gcongr
        calc
          _ ≤ H * H ^ (D + 20) := by gcongr
          _ = H ^ (D + 20 + 1) := by rw [pow_succ' H (D + 20)]
          _ ≤ _ := separate_pow_exponent hH₁ (by omega)
  have hmod : C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * W ≤ W / (100 * H) := by
    have hM4 : H ^ (4 : ℕ) ≤ (M : ℝ) ^ (1 / 10 : ℝ) := by
      rw [← h40]
      exact Real.rpow_le_rpow (by positivity) hMlo (by norm_num)
    rw [Real.rpow_neg hM₀.le, ← div_eq_mul_inv, mul_comm (C * H / _) W, ← mul_div_assoc]
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hM₀ _) (by positivity)).mpr
    calc
      _ = W * ((100 * C) * H ^ 2) := by ring
      _ ≤ W * (H * H ^ 2) := by gcongr
      _ ≤ W * H ^ (4 : ℕ) := by
        rw [← pow_succ']
        exact mul_le_mul_of_nonneg_left (separate_pow_exponent hH₁ (show 3 ≤ 4 by decide)) hW₀.le
      _ ≤ _ := by gcongr
  have hN : (2 * (N : ℝ) + 1) ≤ (200 * C + 5) * H ^ (2 : ℕ) := by
    have hh := Nat.ceil_lt_add_one (a := 100 * C * H ^ (2 : ℕ)) (by positivity)
    have hH2 : 1 ≤ H ^ (2 : ℕ) := one_le_pow₀ hH₁
    dsimp only [N]
    push_cast
    nlinarith only [hh, hH2]
  have hprob : ((2 * M * (2 * N + 1) : ℕ) : ℝ) * (A * (m : ℝ) ^ (-γ)) ≤ H ^ (-d) := by
    rw [Real.rpow_neg (zero_le_one.trans hm₁), Real.rpow_neg hH₀.le, ← div_eq_mul_inv,
      ← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le
        hm₁) _)
        (Real.rpow_pos_of_pos hH₀ _)]
    push_cast
    simp only [one_mul]
    calc
      _ ≤ (4 * H ^ (40 : ℕ) * ((200 * C + 5) * H ^ (2 : ℕ)) * A) * H ^ d := by
        have hM2 : 2 * (M : ℝ) ≤ 4 * H ^ (40 : ℕ) := by linarith only [hMhi]
        have hn' := mul_le_mul hM2 hN (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' hA.le) (by positivity)
      _ = (4 * (200 * C + 5) * A) * ((H ^ (40 : ℕ) * H ^ (2 : ℕ)) * H ^ d) := by ring
      _ ≤ H * ((H ^ (40 : ℕ) * H ^ (2 : ℕ)) * H ^ d) := by gcongr
      _ = H ^ (43 + d) := by
        calc
          _ = H ^ (43 : ℕ) * H ^ d := by ring
          _ = H ^ (43 + d) := by rw [Real.rpow_add hH₀]; norm_num
      _ ≤ _ := hmrpow
  have hmargin (δ : ℝ) (hδ : 0 < δ) (hδH : 2 / δ ≤ H) : 1 / (M : ℝ) < δ := by
    have hδM := mul_le_mul_of_nonneg_left (hH40.trans hMlo) hδ.le
    have hh := (div_le_iff₀ hδ).mp hδH
    exact (div_lt_iff₀ hM₀).mpr (by linarith only [hδM, hh])
  refine ⟨hn₀, hM₀, hs₁, hslo, hshi, ?_, ?_, hH₁, hW₀, ?_, hsC, hRlo, hRhi',
    hRcost, hd₀, hlamQ, hmod, hprob⟩
  · have hh := hmargin _ (sub_pos.mpr hj₁) hj₁H
    linarith only [hh]
  · have hh := hmargin _ (sub_pos.mpr hj₂) hj₂H
    linarith only [hh]
  · exact_mod_cast hmH.trans (hHD.trans hmlo)

private theorem separate_scales (μ : PtNorm 1) {c : ℝ} (hc : 0 < c)
    (growth : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    {C C₀ A γ d j₁ j₂ : ℝ} (hC : 0 < C) (hC₀ : 0 < C₀) (hA : 0 < A) (hγ : 0 < γ)
    (hd : 0 < d) (hj₁ : 1 / 4 < j₁) (hj₂ : j₂ < 3 / 4) (m₀ : ℕ) :
    ∃ D L : ℕ, ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ H : ℝ, H₀ ≤ H →
      ∀ n : ℕ, H ^ L ≤ (n : ℝ) → ∀ lam : ℝ, lam ≤ H ^ (-(L : ℝ)) →
      let M := ⌈H ^ (40 : ℕ)⌉₊
      let m := ⌈H ^ D⌉₊
      let s := n / M
      let N := ⌈100 * C * H ^ (2 : ℕ)⌉₊ + 1
      let Q := scaleR μ n t
      let Qs := scaleR μ s t
      let W := scaleW μ n t
      let R := W / (10 * H * scaleW μ s t)
      let d₀ := Qs / (20 * Real.sqrt m)
      0 < (n : ℝ) ∧ 0 < (M : ℝ) ∧ 0 < s ∧ (n : ℝ) / (2 * M) ≤ s ∧ (s : ℝ) ≤ n / M ∧
      1 / 4 + 1 / (M : ℝ) < j₁ ∧ j₂ < 3 / 4 - 1 / (M : ℝ) ∧
      1 ≤ H ∧ 0 < W ∧ m₀ ≤ m ∧ C₀ * m ≤ s ∧
      1 ≤ R ∧ R ≤ (m : ℝ) ^ γ ∧ C * H * Q ≤ R * Qs ∧ 0 < d₀ ∧ lam * Q ≤ d₀ ∧
      C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * W ≤ W / (100 * H) ∧
      ((2 * M * (2 * N + 1) : ℕ) : ℝ) * (A * (m : ℝ) ^ (-γ)) ≤ H ^ (-d) :=
  separate_scales_core μ hc growth hC hC₀ hA hγ hd hj₁ hj₂ m₀

private theorem separate_center {δ y : ℝ} (hδ : 0 < δ) {N : ℕ} (hy : |y| < N * δ) :
    ∃ k : Fin (2 * N + 1), |y - ((k.val : ℝ) - N) * δ| ≤ δ := by
  let j := ⌊y / δ⌋
  have h₁ : -(N : ℝ) < y / δ := (lt_div_iff₀ hδ).mpr (by linarith only [(abs_lt.mp hy).1])
  have h₂ : y / δ < N := (div_lt_iff₀ hδ).mpr (abs_lt.mp hy).2
  have hj₁ : -(N : ℤ) ≤ j := Int.le_floor.mpr (by simpa only [Int.cast_neg, Int.cast_natCast] using
    h₁.le)
  have hj₂ : j ≤ N := by
    have hh := (Int.floor_le (y / δ)).trans h₂.le
    exact_mod_cast hh
  have hnon : 0 ≤ j + (N : ℤ) := by omega
  have hnat := Int.toNat_of_nonneg hnon
  have hK : (j + (N : ℤ)).toNat < 2 * N + 1 := by omega
  refine ⟨⟨(j + (N : ℤ)).toNat, hK⟩, ?_⟩
  have hcast : ((j + (N : ℤ)).toNat : ℝ) = (j : ℝ) + N := by exact_mod_cast hnat
  change |y - (((j + (N : ℤ)).toNat : ℝ) - N) * δ| ≤ δ
  rw [hcast, add_sub_cancel_right]
  have hlo := (le_div_iff₀ hδ).mp (Int.floor_le (y / δ))
  have hhi := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (y / δ))
  change (j : ℝ) * δ ≤ y at hlo
  change y < ((j : ℝ) + 1) * δ at hhi
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith only [hhi]

private theorem separate_abs_column {b : ℤ} {s : ℕ} {u v : Vertex 1}
    (hu : b ≤ u.1 ∧ u.1 ≤ b + s) (hv : b ≤ v.1 ∧ v.1 ≤ b + s) :
    |((u.1 - v.1 : ℤ) : ℝ)| ≤ (s : ℝ) := by
  have hh : |u.1 - v.1| ≤ (s : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  exact_mod_cast hh

private theorem separate_sum_condOutside {I : Type} [Fintype I] (F : Measure ℝ≥0)
    (T : Set (Edge 1)) (A : Set (Config 1)) (E : I → Set (Config 1)) (ω : Config 1)
    (hAE : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : Edge 1 => F),
      refill T ω ξ ∈ A → refill T ω ξ ∈ ⋃ i, E i)
    (p : ℝ≥0∞) (hp : ∀ i, condOutside (fun _ : Edge 1 => F) T (E i) ω ≤ p) :
    condOutside (fun _ : Edge 1 => F) T A ω ≤ Fintype.card I • p := by
  let P := Measure.infinitePi (fun _ : Edge 1 => F)
  change P ((refill T ω) ⁻¹' A) ≤ _
  calc
    _ ≤ P ((refill T ω) ⁻¹' ⋃ i, E i) := measure_mono_ae (s := (refill T ω) ⁻¹' A) hAE
    _ ≤ ∑' i, P ((refill T ω) ⁻¹' E i) := by
      rw [preimage_iUnion]
      exact measure_iUnion_le _
    _ ≤ ∑' _ : I, p := tsum_le_tsum hp
    _ = _ := by classical simp [tsum_fintype]

open scoped Classical in
private theorem separate_failure_cover (P : Measure (Config 1)) (μ : PtNorm 1)
    {j₁ j₂ C t H lam h : ℝ} {n M m s N : ℕ} {a : ℤ} (Ed : Set (Edge 1))
    (f : Vertex 1 → Vertex 1 → Config 1 → ℝ) (ok : Vertex 1 → Vertex 1 → Config 1 → Prop)
    (hn₀ : (0 : ℝ) < n) (hM : (0 : ℝ) < M) (hs : 0 < s) (hslo : (n : ℝ) / (2 * M) ≤ s)
    (hshi : (s : ℝ) ≤ (n : ℝ) / M) (hj₁' : 1 / 4 + 1 / (M : ℝ) < j₁)
    (hj₂' : j₂ < 3 / 4 - 1 / (M : ℝ)) (hH₁ : 1 ≤ H) (hN : 100 * C * H ^ (2 : ℕ) < (N : ℝ)) :
    let W := scaleW μ n t
    let Q := scaleR μ n t
    let R := W / (10 * H * scaleW μ s t)
    let d₀ := scaleR μ s t / (20 * Real.sqrt m)
    let δ := W / (100 * H)
    0 < W → C * H * Q ≤ R * scaleR μ s t → lam * Q ≤ d₀ →
    C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * W ≤ δ →
    0 < δ → R * scaleW μ s t = 10 * δ →
    let adm (ω : Config 1) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y) :=
      (a : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ a + n / 4 ∧
        (a : ℝ) + 3 * n / 4 ≤ y.1 ∧ y.1 ≤ a + (n : ℤ) ∧ ok x y ω ∧
        ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ Ed
    let val (ω : Config 1) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y) :=
      f x y ω + reducedCost μ t (deriv (slopeCost μ) t) ω π
    let ι := Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y
    let src : ι → Vertex 1 := fun k => k.1
    let tgt : ι → Vertex 1 := fun k => k.2.1
    let wk (k : ι) : (latticeGraph 1).Walk (src k) (tgt k) := k.2.2
    let avail (k : ι) (ω : Config 1) := adm ω (src k) (tgt k) (wk k)
    let cost (k : ι) (ω : Config 1) := val ω (src k) (tgt k) (wk k)
    let U := separateInf avail cost
    (∀ᵐ ω ∂P, (∀ k, avail k ω → U ω ≤ cost k ω) ∧ ∃ k, avail k ω ∧ cost k ω = U ω) →
    let I := Fin (2 * M) × Fin (2 * N + 1)
    let b (i : I) : ℤ := a + (i.1.val * s : ℕ)
    let Center (i : I) : ℝ := h + ((i.2.val : ℝ) - N) * δ
    let Inside (i : I) : Prop := (a : ℝ) + n / 4 < b i ∧ ((b i + (s : ℤ) : ℤ) : ℝ) < a + 3 * n / 4
    let S (i : I) := bandBox t (Center i) (b i) s (2 * R * scaleW μ s t)
    let avoids (i : I) (k : ι) (ω : Config 1) :=
      avail k ω ∧ ∀ d ∈ (wk k).darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ S i
    let Z (i : I) := separateInf (avoids i) cost
    let E (i : I) : Set (Config 1) :=
      if Inside i then compareWitnessEvent wk avail cost U (Z i) μ t (Center i) R d₀ (b i) s else ∅
    let Failure : Set (Config 1) := {ω | ∃ (x y x' y' z z' : Vertex 1)
      (π : (latticeGraph 1).Walk x y) (π' : (latticeGraph 1).Walk x' y'), adm ω x y π ∧ adm ω x'
      y' π' ∧ (∀ (x'' y'' : Vertex 1) (π'' : (latticeGraph 1).Walk x'' y''), adm ω x'' y'' π'' →
      val ω x y π ≤ val ω x'' y'' π'' + lam * scaleR μ n t ∧ val ω x' y' π' ≤ val ω x'' y'' π'' +
      lam * scaleR μ n t) ∧
          |lineOffset t h x| ≤ H * scaleW μ n t ∧ |lineOffset t h y| ≤ H * scaleW μ n t ∧
          |lineOffset t h x'| ≤ H * scaleW μ n t ∧ |lineOffset t h y'| ≤ H * scaleW μ n t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π' ≤ H * scaleR μ n t ∧
          z ∈ π.support ∧ z' ∈ π'.support ∧ z.1 = z'.1 ∧
          j₁ * n ≤ ((z.1 - a : ℤ) : ℝ) ∧ ((z.1 - a : ℤ) : ℝ) ≤ j₂ * n ∧
          scaleW μ n t / H < |((z.2 0 - z'.2 0 : ℤ) : ℝ)|} ∩
          visitControlEvent μ t h a n M H C
    ∀ᵐ ω ∂P, ω ∈ Failure → ω ∈ ⋃ i, E i := by
  classical
  intro W Q R d₀ δ hW hRcost hlamQ hmod hδ hwidth adm val ι src tgt wk avail cost U hmin
    I b Center Inside S avoids Z E Failure
  filter_upwards [hmin] with ω ⟨hlower, k₀, hk₀, hk₀U⟩ hfail
  obtain ⟨⟨x, y, x', y', z, z', π, π', hπ, hπ', hslack, hx, hy, hx', hy', hr, hr',
    hz, hz', hzz', hz₁, hz₂, hsep⟩, hctrl⟩ := hfail
  obtain ⟨k, hbk, hik, hbquarter, hkquarter⟩ :=
    separate_band_cover hn₀ hM hs hslo hshi hj₁' hj₂' hz₁ hz₂
  let b₀ : ℤ := a + (k.val * s : ℕ)
  have hEnd {u v : Vertex 1} {ρ : (latticeGraph 1).Walk u v} (hρ : adm ω u v ρ) :
      a ≤ u.1 ∧ u.1 ≤ b₀ ∧ b₀ + (s : ℤ) ≤ v.1 ∧ v.1 ≤ a + (n : ℤ) := by
    have hh₁ : (u.1 : ℝ) ≤ b₀ := hρ.2.1.trans hbquarter.le
    have hh₂ : ((b₀ + (s : ℤ) : ℤ) : ℝ) ≤ v.1 := hkquarter.le.trans hρ.2.2.1
    exact ⟨by exact_mod_cast hρ.1, by exact_mod_cast hh₁, by exact_mod_cast hh₂, hρ.2.2.2.1⟩
  have hab : a ≤ b₀ := by
    have hh : (a : ℝ) ≤ b₀ := by linarith only [hn₀, hbquarter]
    exact_mod_cast hh
  have hba : b₀ + (s : ℤ) ≤ a + (n : ℤ) := by
    have hh : ((b₀ + (s : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) + n := by linarith only [hn₀, hkquarter]
    exact_mod_cast hh
  have hbs : b₀ ≤ b₀ + (s : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hEnd' {u v : Vertex 1} {ρ : (latticeGraph 1).Walk u v} (hρ : adm ω u v ρ) :
      a ≤ u.1 ∧ u.1 ≤ a + (n : ℤ) ∧ a ≤ v.1 ∧ v.1 ≤ a + (n : ℤ) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hEnd hρ
    exact ⟨h₁, h₂.trans (hbs.trans hba), hab.trans (hbs.trans h₃), h₄⟩
  obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := hEnd' hπ
  obtain ⟨hx₁', hx₂', hy₁', hy₂'⟩ := hEnd' hπ'
  have hctrlπ := hctrl x y π hx₁ hx₂ hy₁ hy₂ hx hy hr
  have hctrlπ' := hctrl x' y' π' hx₁' hx₂' hy₁' hy₂' hx' hy' hr'
  have hzBand : b₀ ≤ z.1 ∧ z.1 ≤ b₀ + s := ⟨hbk, hik⟩
  have hzBand' : b₀ ≤ z'.1 ∧ z'.1 ≤ b₀ + s := hzz' ▸ hzBand
  have hclose {u v : Vertex 1} {ρ : (latticeGraph 1).Walk u v} {w : Vertex 1}
      (hw : w ∈ ρ.support) (hwB : b₀ ≤ w.1 ∧ w.1 ≤ b₀ + s)
      (hmodρ : ∀ z ∈ ρ.support, ∀ z' ∈ ρ.support, a ≤ z.1 → z.1 ≤ a + n →
        a ≤ z'.1 → z'.1 ≤ a + n → |((z.1 - z'.1 : ℤ) : ℝ)| ≤ 2 * (n : ℝ) / M →
        |lineOffset t h z - lineOffset t h z'| ≤ C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * W)
      (v' : Vertex 1) (hv' : v' ∈ ρ.support) (hbV : b₀ ≤ v'.1) (hVb : v'.1 ≤ b₀ + s) :
      |lineOffset t h v' - lineOffset t h w| ≤ δ := by
    have hlen : (s : ℝ) ≤ 2 * (n : ℝ) / M := by
      rw [mul_div_assoc]
      linarith only [hshi, div_nonneg hn₀.le hM.le]
    exact (hmodρ v' hv' w hw (hab.trans hbV) (hVb.trans hba) (hab.trans hwB.1)
      (hwB.2.trans hba) ((separate_abs_column ⟨hbV, hVb⟩ hwB).trans hlen)).trans hmod
  have hloc := hctrlπ.1 z hz (hab.trans hbk) (hik.trans hba)
  have hgrid : |lineOffset t h z| < (N : ℝ) * δ := by
    apply hloc.trans_lt
    change C * H * W < (N : ℝ) * (W / (100 * H))
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    have hh := mul_lt_mul_of_pos_right hN hW
    linarith only [show C * H * W * (100 * H) = 100 * C * H ^ 2 * W by ring, hh]
  obtain ⟨j, hjcenter⟩ := separate_center hδ hgrid
  let i : I := (k, j)
  have hi : Inside i := ⟨hbquarter, hkquarter⟩
  have hoff (w : Vertex 1) :
      lineOffset t (Center i) w = lineOffset t h w - ((j.val : ℝ) - N) * δ := by
    simp only [lineOffset, Center, i]
    ring
  have hcenter : |lineOffset t (Center i) z| ≤ δ := by rwa [hoff]
  have hsign (u v : Vertex 1) :
      |lineOffset t (Center i) u - lineOffset t (Center i) v| =
        |lineOffset t h u - lineOffset t h v| := by
    rw [hoff, hoff]
    congr 1
    ring
  have hnear (w : Vertex 1) (hw : w ∈ π.support) (hbw : b₀ ≤ w.1) (hwb : w.1 ≤ b₀ + s) :
      |lineOffset t (Center i) w| ≤ R * scaleW μ s t := by
    have hcl := hclose hz hzBand hctrlπ.2.2 w hw hbw hwb
    have htri := abs_sub_le (lineOffset t (Center i) w) (lineOffset t (Center i) z) 0
    rw [hsign, sub_zero, sub_zero] at htri
    rw [hwidth]
    linarith only [hcl, htri, hcenter, hδ]
  have hsep' : W / H < |lineOffset t (Center i) z - lineOffset t (Center i) z'| := by
    have heq : lineOffset t (Center i) z - lineOffset t (Center i) z' =
        ((z.2 0 - z'.2 0 : ℤ) : ℝ) := by
      simp only [lineOffset, Int.cast_sub, hzz']
      ring
    rw [heq]
    exact hsep
  have hδeq : W / H = 100 * δ := by dsimp [δ]; field_simp
  have hfar (w : Vertex 1) (hw : w ∈ π'.support) (hbw : b₀ ≤ w.1) (hwb : w.1 ≤ b₀ + s) :
      2 * R * scaleW μ s t < |lineOffset t (Center i) w| := by
    have hcl := hclose hz' hzBand' hctrlπ'.2.2 w hw hbw hwb
    have htri₁ := abs_sub_le (lineOffset t (Center i) z) 0 (lineOffset t (Center i) z')
    have htri₂ := abs_sub_le 0 (lineOffset t (Center i) w) (lineOffset t (Center i) z')
    rw [sub_zero, abs_sub_comm (0 : ℝ), sub_zero] at htri₁
    rw [abs_sub_comm (0 : ℝ) (lineOffset t (Center i) z'), sub_zero,
      abs_sub_comm (0 : ℝ) (lineOffset t (Center i) w), sub_zero, hsign] at htri₂
    rw [hδeq] at hsep'
    rw [mul_assoc, hwidth]
    linarith only [hcl, htri₁, htri₂, hcenter, hsep', hδ]
  let k' : ι := ⟨x', y', π'⟩
  have hk' : avoids i k' ω := ⟨hπ', separate_darts_avoid_bandBox _ hfar⟩
  have hZb := separate_inf_bounds (fun k hk => hlower k hk.1) hk'
  have hsv := hslack _ _ _ hk₀
  change cost ⟨x, y, π⟩ ω ≤ cost k₀ ω + lam * Q ∧ cost k' ω ≤ cost k₀ ω + lam * Q at hsv
  rw [hk₀U] at hsv
  have hdif : |U ω - Z i ω| ≤ d₀ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hZb.1)]
    linarith only [hZb.2, hsv.2, hlamQ]
  obtain ⟨u, v, p, q, r, hπeq, hu, hv, hq⟩ :=
    separate_crossing_piece π hs (hEnd hπ).2.1 (hEnd hπ).2.2.1
  have hqb (w : Vertex 1) (hw : w ∈ q.support) : b₀ ≤ w.1 ∧ w.1 ≤ b₀ + s := by
    rcases hq w hw with hh | rfl | rfl
    · exact ⟨hh.1.le, hh.2.le⟩
    · exact ⟨hu.ge, hu.le.trans hbs⟩
    · exact ⟨hbs.trans hv.ge, hv.le⟩
  have hqs (w : Vertex 1) (hw : w ∈ q.support) : w ∈ π.support := by
    rw [hπeq]
    exact Walk.support_subset_support_append_right _ _ (Walk.support_subset_support_append_left _
      _ hw)
  have hqr : reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ C * H * Q :=
    hctrlπ.2.1 u v p q r hπeq (hab.trans hu.ge) (hu.le.trans (hbs.trans hba))
      ((hab.trans hbs).trans hv.ge) (hv.le.trans hba)
  let k₁ : ι := ⟨x, y, p.append (q.bypass.append r)⟩
  have hπd := hπ.2.2.2.2.2
  rw [hπeq, Walk.darts_append, Walk.darts_append] at hπd
  have hk₁ : avail k₁ ω := by
    change adm ω _ _ _
    refine ⟨hπ.1, hπ.2.1, hπ.2.2.1, hπ.2.2.2.1, hπ.2.2.2.2.1, ?_⟩
    intro d hd
    change d ∈ (p.append (q.bypass.append r)).darts at hd
    simp only [Walk.darts_append, List.mem_append] at hd
    apply hπd
    simp only [List.mem_append]
    exact hd.imp_right (fun hh => hh.imp_left (fun hm => q.darts_bypass_subset_darts hm))
  have hbypass : (walkCost ω q.bypass : ℝ) ≤ walkCost ω q := by
    exact_mod_cast Infra.FPP.walkCost_bypass_le ω q
  have hcost₁ : cost k₁ ω ≤ cost ⟨x, y, π⟩ ω := by
    change f x y ω + reducedCost μ t _ ω (p.append (q.bypass.append r)) ≤
      f x y ω + reducedCost μ t _ ω π
    rw [hπeq]
    have hc := separate_replacement_le μ t (deriv (slopeCost μ) t) (le_refl ω) p q q.bypass r
    linarith only [hc, hbypass]
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [show E i = _ from ite_eq_left hi]
  refine ⟨hdif, k₁, hk₁, ?_, u, v, p, q.bypass, r, rfl, ?_, ?_, ?_⟩
  · linarith only [hcost₁, hsv.1, hlamQ]
  · exact ⟨q.bypass_isPath, hu, hv, fun w hw => hq w (q.support_bypass_subset_support hw)⟩
  · intro w hw
    have hwq := q.support_bypass_subset_support hw
    exact hnear w (hqs w hwq) (hqb w hwq).1 (hqb w hwq).2
  · dsimp only [reducedCost] at hqr ⊢
    linarith only [hbypass, hqr, hRcost]

/-- The statement assumed as `h_compare_of_useful` in `separate_of_useful_of_inputs`. -/
private abbrev CompareOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ γ B : ℝ, 0 < γ ∧ 0 ≤ B ∧ ∀ L₀ pstar : ℝ, 0 < pstar → ∀ l₀ : ℕ,
        ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop, B + 3 < L₀ →
        (∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, l ≤ 2 * l' → l' ≤ 3 * l → ∀ (a' : ℤ) (h' : ℝ),
          ENNReal.ofReal pstar ≤ P (boxEvent μ t h' Adm B L₀ l a' l')) →
        ∀ m : ℕ, m₀ ≤ m → ∀ s : ℕ, C₀ * m ≤ s → ∀ R : ℝ, 1 ≤ R → R ≤ (m : ℝ) ^ γ →
        ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ scaleR μ s t / (20 * Real.sqrt m) →
        ∀ (a : ℤ) (h : ℝ) {ι : Type} [Countable ι] (src tgt : ι → Vertex 1)
          (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k)) (avail : ι → Config 1 → Prop)
          (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ),
        (∀ k, MeasurableSet {ω | avail k ω}) → (∀ k, Measurable (val k)) → Measurable U →
        Measurable Z →
        (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          (avail k ω ↔ avail k ω')) →
        (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          ω ≤ ω' → val k ω ≤ val k ω') →
        (∀ k (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
          (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) →
          ∀ q' : (latticeGraph 1).Walk x y, Adm x y q' →
          (∀ d ∈ q'.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ bandBox t h a s (2 * R * scaleW μ s
            t)) →
          ∃ k', (∀ ω, avail k ω → avail k' ω) ∧
                ∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
                  ω' ≤ ω → val k' ω' ≤ val k ω - walkCost ω q + walkCost ω' q') →
        (∀ᵐ ω ∂P, (∀ k, avail k ω → U ω ≤ val k ω) ∧ ∃ k, avail k ω ∧ val k ω = U ω) →
        (∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          Z ω = Z ω') →
        ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (bandBox t h a s (2 * R * scaleW μ s t))
          {ω | |U ω - Z ω| ≤ d₀ ∧ ∃ k, avail k ω ∧ val k ω ≤ U ω + d₀ ∧
                ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk
                  x y)
                  (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) ∧
                  IsBandCrossing a s q ∧ (∀ z ∈ q.support, |lineOffset t h z| ≤ R * scaleW μ s t) ∧
                  reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ R * scaleR μ s t} ω ≤
          ENNReal.ofReal (C * (m : ℝ) ^ (-γ))

/-- The statement assumed as `h_boxEvent_prob_of_useful` in `separate_of_useful_of_inputs`. -/
private abbrev BoxEventProbOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ) (_hB : 0 ≤ B),
        ∃ L₀ pstar : ℝ, B + 3 < L₀ ∧ 0 < pstar ∧ ∃ l₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, l ≤ 2 * l' → l' ≤ 3 * l → ∀ (a : ℤ) (h : ℝ),
          ENNReal.ofReal pstar ≤ P (boxEvent μ t h (fun _ _ _ => True) B L₀ l a l')

/-- The statement assumed as `h_scaleR_growth` in `separate_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The proof of `separate_of_useful_of_inputs`, stated with names for its long hypotheses. -/
private theorem separate_of_useful_of_inputs_core (h_compare_of_useful : CompareOfUsefulInput)
    (h_boxEvent_prob_of_useful : BoxEventProbOfUsefulInput) (h_scaleR_growth : ScaleRGrowthInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (j₁ j₂ : ℝ) (hj₁ : 1 / 4 < j₁) (_hj : j₁ < j₂) (hj₂ : j₂ < 3 / 4) (d₁ : ℝ) (hd₁ : 0 < d₁)
    (C : ℝ) (hC : 0 < C) :
    ∃ L : ℕ, ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ H : ℝ, H₀ ≤ H →
    ∀ n : ℕ, H ^ L ≤ (n : ℝ) → ∀ lam : ℝ, 0 ≤ lam → lam ≤ H ^ (-(L : ℝ)) →
    ∀ (a : ℤ) (h : ℝ) (Ed : Set (Edge 1)), midHalfEdges a n ⊆ Ed →
    ∀ (f : Vertex 1 → Vertex 1 → Config 1 → ℝ) (ok : Vertex 1 → Vertex 1 → Config 1 → Prop),
    (∀ x y, Measurable (f x y)) → (∀ x y, MeasurableSet {ω | ok x y ω}) →
    (∀ x y (ω ω' : Config 1), (∀ e ∉ midHalfEdges a n, ω e = ω' e) →
      f x y ω = f x y ω' ∧ (ok x y ω ↔ ok x y ω')) →
    let adm : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop :=
      fun ω x y π => (a : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ a + n / 4 ∧ (a : ℝ) + 3 * n / 4 ≤ y.1 ∧
        y.1 ≤ a + n ∧ ok x y ω ∧ ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ Ed
    let val : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → ℝ :=
      fun ω x y π => f x y ω + reducedCost μ t (deriv (slopeCost μ) t) ω π
    (∀ᵐ ω ∂P, ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), adm ω x y π ∧
      ∀ (x' y' : Vertex 1) (π' : (latticeGraph 1).Walk x' y'), adm ω x' y' π' →
        val ω x y π ≤ val ω x' y' π') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n)
      ({ω | ∃ (x y x' y' z z' : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (π' : (latticeGraph 1).Walk x' y'),
        adm ω x y π ∧ adm ω x' y' π' ∧
        (∀ (x'' y'' : Vertex 1) (π'' : (latticeGraph 1).Walk x'' y''), adm ω x'' y'' π'' →
          val ω x y π ≤ val ω x'' y'' π'' + lam * scaleR μ n t ∧
          val ω x' y' π' ≤ val ω x'' y'' π'' + lam * scaleR μ n t) ∧
        |lineOffset t h x| ≤ H * scaleW μ n t ∧ |lineOffset t h y| ≤ H * scaleW μ n t ∧
        |lineOffset t h x'| ≤ H * scaleW μ n t ∧ |lineOffset t h y'| ≤ H * scaleW μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π' ≤ H * scaleR μ n t ∧
        z ∈ π.support ∧ z' ∈ π'.support ∧ z.1 = z'.1 ∧
        j₁ * n ≤ ((z.1 - a : ℤ) : ℝ) ∧ ((z.1 - a : ℤ) : ℝ) ≤ j₂ * n ∧
        scaleW μ n t / H < |((z.2 0 - z'.2 0 : ℤ) : ℝ)|} ∩
        visitControlEvent μ t h a n ⌈H ^ (40 : ℕ)⌉₊ H C) ω ≤
      ENNReal.ofReal (H ^ (-d₁)) := by
  classical
  obtain ⟨γ, B, hγ, hB, hcompare⟩ := h_compare_of_useful F hU P hP μ hμ
  obtain ⟨L₀, pstar, hL₀, hpstar, l₀, hbox⟩ := h_boxEvent_prob_of_useful F hU P hP μ hμ B hB
  obtain ⟨A, C₀, hA, hC₀, m₀, hcompare⟩ := hcompare L₀ pstar hpstar l₀
  obtain ⟨c, hc, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨D, L, H₀, hH₀, hscales⟩ := separate_scales μ hc hgrowth hC hC₀ hA hγ hd₁
    hj₁ hj₂ m₀
  refine ⟨L, H₀, hH₀, ?_⟩
  intro t ht H hH n hn lam _hlam₀ hlam a h Ed hEd f ok hf hok hfixed adm val hatt
  let M := ⌈H ^ (40 : ℕ)⌉₊
  let m := ⌈H ^ D⌉₊
  let s := n / M
  let N := ⌈100 * C * H ^ (2 : ℕ)⌉₊ + 1
  let W := scaleW μ n t
  let Q := scaleR μ n t
  let R := W / (10 * H * scaleW μ s t)
  let d₀ := scaleR μ s t / (20 * Real.sqrt m)
  obtain ⟨hn₀, hM, hs, hslo, hshi, hj₁', hj₂', hH₁, hW, hm, hsC, hR₁, hR₂, hRcost,
    hd₀, hlamQ, hmod, hprob⟩ := hscales t ht H hH n hn lam hlam
  have hHpos : 0 < H := zero_lt_one.trans_le hH₁
  let δ := W / (100 * H)
  have hδ : 0 < δ := div_pos hW (by positivity)
  have hwidth : R * scaleW μ s t = 10 * δ := by
    have hWs := scaleW_pos μ (show 0 < (s : ℝ) by exact_mod_cast hs) t
    dsimp [R, δ]
    field_simp
    ring
  let ι := Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y
  let src : ι → Vertex 1 := fun k => k.1
  let tgt : ι → Vertex 1 := fun k => k.2.1
  let wk (k : ι) : (latticeGraph 1).Walk (src k) (tgt k) := k.2.2
  let avail (k : ι) (ω : Config 1) := adm ω (src k) (tgt k) (wk k)
  let cost (k : ι) (ω : Config 1) := val ω (src k) (tgt k) (wk k)
  let U := separateInf avail cost
  have havail (k : ι) : MeasurableSet {ω | avail k ω} := by
    change MeasurableSet {ω | (a : ℝ) ≤ (src k).1 ∧ ((src k).1 : ℝ) ≤ a + n / 4 ∧
      (a : ℝ) + 3 * n / 4 ≤ (tgt k).1 ∧ (tgt k).1 ≤ a + (n : ℤ) ∧ ok (src k) (tgt k) ω ∧
      ∀ d ∈ (wk k).darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ Ed}
    simp only [ofPred_and]
    exact .inter (.const _) (.inter (.const _) (.inter (.const _) (.inter (.const _)
      (.inter (hok _ _) (.const _)))))
  have hcost (k : ι) : Measurable (cost k) :=
    (hf _ _).add ((Infra.FPP.measurable_walkCost_real (wk k)).sub_const _)
  have hU : Measurable U := separate_inf_measurable avail cost havail hcost
  have hmin : ∀ᵐ ω ∂P, (∀ k, avail k ω → U ω ≤ cost k ω) ∧
      ∃ k, avail k ω ∧ cost k ω = U ω := by
    filter_upwards [hatt] with ω ⟨x, y, π, hπ, hminimal⟩
    let k : ι := ⟨x, y, π⟩
    have hk : avail k ω := hπ
    have hlower (j : ι) (hj : avail j ω) : cost k ω ≤ cost j ω := hminimal _ _ _ hj
    have heq : cost k ω = U ω :=
      le_antisymm (separate_inf_bounds hlower hk).1 (separate_inf_bounds hlower hk).2
    exact ⟨fun j hj => heq ▸ hlower j hj, k, hk, heq⟩
  let I := Fin (2 * M) × Fin (2 * N + 1)
  let b (i : I) : ℤ := a + (i.1.val * s : ℕ)
  let Center (i : I) : ℝ := h + ((i.2.val : ℝ) - N) * δ
  let Inside (i : I) : Prop := (a : ℝ) + n / 4 < b i ∧
    ((b i + (s : ℤ) : ℤ) : ℝ) < a + 3 * n / 4
  let S (i : I) := bandBox t (Center i) (b i) s (2 * R * scaleW μ s t)
  let avoids (i : I) (k : ι) (ω : Config 1) :=
    avail k ω ∧ ∀ d ∈ (wk k).darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ S i
  let Z (i : I) := separateInf (avoids i) cost
  let E (i : I) : Set (Config 1) :=
    if Inside i then compareWitnessEvent wk avail cost U (Z i) μ t (Center i) R d₀ (b i) s else ∅
  have hPpi : P = Measure.infinitePi (fun _ : Edge 1 => F) := Infra.FPP.IsIIDWeights.eq_infinitePi
    hP
  have hE (i : I) : ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n) (E i) ω ≤
      ENNReal.ofReal (A * (m : ℝ) ^ (-γ)) := by
    by_cases hi : Inside i
    · have hS : S i ⊆ midHalfEdges a n := separate_bandBox_subset_midHalf hi.1 hi.2
      have hprice (k : ι) (ω ω' : Config 1) (he : ∀ e ∉ S i, ω e = ω' e) :=
        hfixed (src k) (tgt k) ω ω' (fun e he' => he e (fun hm => he' (hS hm)))
      have hav (k : ι) (ω ω' : Config 1) (he : ∀ e ∉ S i, ω e = ω' e) :
          avail k ω ↔ avail k ω' := by
        dsimp only [avail, adm]
        rw [(hprice k ω ω' he).2]
      have hmo (k : ι) (ω ω' : Config 1) (he : ∀ e ∉ S i, ω e = ω' e) (hle : ω ≤ ω') :
          cost k ω ≤ cost k ω' := by
        have hle' : (walkCost ω (wk k) : ℝ) ≤ walkCost ω' (wk k) := by
          exact_mod_cast separate_walkCost_mono hle (wk k)
        dsimp only [cost, val, reducedCost]
        rw [(hprice k ω ω' he).1]
        exact add_le_add_right (sub_le_sub_right hle' _) _
      have hsubst (k : ι) (u v : Vertex 1) (p : (latticeGraph 1).Walk (src k) u)
          (q : (latticeGraph 1).Walk u v) (r : (latticeGraph 1).Walk v (tgt k))
          (hπ : wk k = p.append (q.append r)) (q' : (latticeGraph 1).Walk u v) (_ : True)
          (hq' : ∀ d ∈ q'.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ S i) :
          ∃ k', (∀ ω, avail k ω → avail k' ω) ∧ ∀ ω ω', (∀ e ∉ S i, ω e = ω' e) →
            ω' ≤ ω → cost k' ω' ≤ cost k ω - walkCost ω q + walkCost ω' q' := by
        let k' : ι := ⟨src k, tgt k, p.append (q'.append r)⟩
        refine ⟨k', ?_, ?_⟩
        · intro ω hω
          change adm ω _ _ _ at hω ⊢
          refine ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.1, hω.2.2.2.2.1, ?_⟩
          intro d hd
          change d ∈ (p.append (q'.append r)).darts at hd
          simp only [Walk.darts_append, List.mem_append] at hd
          rcases hd with hd | hd | hd
          · exact hω.2.2.2.2.2 d (by rw [hπ, Walk.darts_append]; exact List.mem_append_left _ hd)
          · exact hEd (hS (hq' d hd))
          · exact hω.2.2.2.2.2 d (by
              rw [hπ, Walk.darts_append, Walk.darts_append]
              exact List.mem_append_right _ (List.mem_append_right _ hd))
        · intro ω ω' he hle
          change f (src k) (tgt k) ω' + reducedCost μ t _ ω' (p.append (q'.append r)) ≤
            f (src k) (tgt k) ω + reducedCost μ t _ ω (wk k) - walkCost ω q + walkCost ω' q'
          rw [← (hprice k ω ω' he).1, hπ]
          linarith only [separate_replacement_le μ t (deriv (slopeCost μ) t) hle p q q' r]
      have hZ : Measurable (Z i) := separate_inf_measurable _ _ (fun k =>
        (havail k).inter (.const _)) hcost
      have hZout (ω ω' : Config 1) (he : ∀ e ∉ S i, ω e = ω' e) : Z i ω = Z i ω' := by
        apply separate_inf_congr
        · intro k
          dsimp only [avoids]
          rw [hav k ω ω' he]
        · intro k hk
          have hw : walkCost ω (wk k) = walkCost ω' (wk k) := by
            apply Infra.FPP.walkCost_congr
            intro e hem
            obtain ⟨d, hd, heq⟩ := List.mem_map.mp hem
            have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
            rw [← he']
            exact he _ (hk.2 d hd)
          dsimp only [cost, val, reducedCost]
          rw [(hprice k ω ω' he).1, hw]
      have hbnd := hcompare t ht (fun _ _ _ => True) hL₀ (hbox t ht) m hm s hsC R hR₁ hR₂
        d₀ hd₀ le_rfl (b i) (Center i) src tgt wk avail cost U (Z i) havail hcost hU hZ
        hav hmo hsubst hmin hZout
      rw [hPpi] at hbnd ⊢
      have hmeas := compare_witnessEvent_measurable wk avail cost U (Z i) havail hcost hU hZ
        μ t (Center i) R d₀ (b i) s
      simpa only [E, ite_eq_left hi] using
        separate_condOutside_le_of_subset F hS hmeas hbnd
    · simp [E, hi, condOutside]
  let Failure : Set (Config 1) :=
    {ω | ∃ (x y x' y' z z' : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (π' : (latticeGraph 1).Walk x' y'),
        adm ω x y π ∧ adm ω x' y' π' ∧
        (∀ (x'' y'' : Vertex 1) (π'' : (latticeGraph 1).Walk x'' y''), adm ω x'' y'' π'' →
          val ω x y π ≤ val ω x'' y'' π'' + lam * scaleR μ n t ∧
          val ω x' y' π' ≤ val ω x'' y'' π'' + lam * scaleR μ n t) ∧
        |lineOffset t h x| ≤ H * scaleW μ n t ∧ |lineOffset t h y| ≤ H * scaleW μ n t ∧
        |lineOffset t h x'| ≤ H * scaleW μ n t ∧ |lineOffset t h y'| ≤ H * scaleW μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π' ≤ H * scaleR μ n t ∧
        z ∈ π.support ∧ z' ∈ π'.support ∧ z.1 = z'.1 ∧
        j₁ * n ≤ ((z.1 - a : ℤ) : ℝ) ∧ ((z.1 - a : ℤ) : ℝ) ≤ j₂ * n ∧
        scaleW μ n t / H < |((z.2 0 - z'.2 0 : ℤ) : ℝ)|} ∩
        visitControlEvent μ t h a n M H C
  have hcover : ∀ᵐ ω ∂P, ω ∈ Failure → ω ∈ ⋃ i, E i :=
    separate_failure_cover P μ Ed f ok hn₀ hM hs hslo hshi hj₁' hj₂' hH₁
      (by simp only [N, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (100 * C * H ^ (2 : ℕ))])
      hW hRcost
      hlamQ hmod hδ hwidth hmin
  have hcover' := ae_ae_refill (fun _ : Edge 1 => F) (midHalfEdges a n) (hPpi ▸ hcover)
  rw [hPpi]
  filter_upwards [hcover', ae_all_iff.mpr (fun i => hPpi ▸ hE i)] with ω hcov hp
  change condOutside (fun _ : Edge 1 => F) (midHalfEdges a n) Failure ω ≤ _
  refine (separate_sum_condOutside F _ Failure E ω hcov _ hp).trans ?_
  simp only [I, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (show 0 ≤ (((2 * M * (2 * N + 1) : ℕ) : ℝ)) by positivity)]
  exact ENNReal.ofReal_le_ofReal hprob

/-- Separation in the middle slab, conditional on the published comparison, box, and growth results.
-/
theorem separate_of_useful_of_inputs
    (h_compare_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ γ B : ℝ, 0 < γ ∧ 0 ≤ B ∧ ∀ L₀ pstar : ℝ, 0 < pstar → ∀ l₀ : ℕ,
        ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop, B + 3 < L₀ →
        (∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, l ≤ 2 * l' → l' ≤ 3 * l → ∀ (a' : ℤ) (h' : ℝ),
          ENNReal.ofReal pstar ≤ P (boxEvent μ t h' Adm B L₀ l a' l')) →
        ∀ m : ℕ, m₀ ≤ m → ∀ s : ℕ, C₀ * m ≤ s → ∀ R : ℝ, 1 ≤ R → R ≤ (m : ℝ) ^ γ →
        ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ scaleR μ s t / (20 * Real.sqrt m) →
        ∀ (a : ℤ) (h : ℝ) {ι : Type} [Countable ι] (src tgt : ι → Vertex 1)
          (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k)) (avail : ι → Config 1 → Prop)
          (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ),
        (∀ k, MeasurableSet {ω | avail k ω}) → (∀ k, Measurable (val k)) → Measurable U →
        Measurable Z →
        (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          (avail k ω ↔ avail k ω')) →
        (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          ω ≤ ω' → val k ω ≤ val k ω') →
        (∀ k (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
          (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) →
          ∀ q' : (latticeGraph 1).Walk x y, Adm x y q' →
          (∀ d ∈ q'.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ bandBox t h a s (2 * R * scaleW μ s
            t)) →
          ∃ k', (∀ ω, avail k ω → avail k' ω) ∧
                ∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
                  ω' ≤ ω → val k' ω' ≤ val k ω - walkCost ω q + walkCost ω' q') →
        (∀ᵐ ω ∂P, (∀ k, avail k ω → U ω ≤ val k ω) ∧ ∃ k, avail k ω ∧ val k ω = U ω) →
        (∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          Z ω = Z ω') →
        ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (bandBox t h a s (2 * R * scaleW μ s t))
          {ω | |U ω - Z ω| ≤ d₀ ∧ ∃ k, avail k ω ∧ val k ω ≤ U ω + d₀ ∧
                ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk
                  x y)
                  (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) ∧
                  IsBandCrossing a s q ∧ (∀ z ∈ q.support, |lineOffset t h z| ≤ R * scaleW μ s t) ∧
                  reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ R * scaleR μ s t} ω ≤
          ENNReal.ofReal (C * (m : ℝ) ^ (-γ)))
    (h_boxEvent_prob_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ) (_hB : 0 ≤ B),
        ∃ L₀ pstar : ℝ, B + 3 < L₀ ∧ 0 < pstar ∧ ∃ l₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, l ≤ 2 * l' → l' ≤ 3 * l → ∀ (a : ℤ) (h : ℝ),
          ENNReal.ofReal pstar ≤ P (boxEvent μ t h (fun _ _ _ => True) B L₀ l a l'))
    (h_scaleR_growth :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (j₁ j₂ : ℝ) (hj₁ : 1 / 4 < j₁) (_hj : j₁ < j₂)
    (hj₂ : j₂ < 3 / 4) (d₁ : ℝ) (hd₁ : 0 < d₁) (C : ℝ) (hC : 0 < C) :
    ∃ L : ℕ, ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ H : ℝ, H₀ ≤ H →
    ∀ n : ℕ, H ^ L ≤ (n : ℝ) → ∀ lam : ℝ, 0 ≤ lam → lam ≤ H ^ (-(L : ℝ)) →
    ∀ (a : ℤ) (h : ℝ) (Ed : Set (Edge 1)), midHalfEdges a n ⊆ Ed →
    ∀ (f : Vertex 1 → Vertex 1 → Config 1 → ℝ) (ok : Vertex 1 → Vertex 1 → Config 1 → Prop),
    (∀ x y, Measurable (f x y)) → (∀ x y, MeasurableSet {ω | ok x y ω}) →
    (∀ x y (ω ω' : Config 1), (∀ e ∉ midHalfEdges a n, ω e = ω' e) →
      f x y ω = f x y ω' ∧ (ok x y ω ↔ ok x y ω')) →
    let adm : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop :=
      fun ω x y π => (a : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ a + n / 4 ∧ (a : ℝ) + 3 * n / 4 ≤ y.1 ∧
        y.1 ≤ a + n ∧ ok x y ω ∧ ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ Ed
    let val : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → ℝ :=
      fun ω x y π => f x y ω + reducedCost μ t (deriv (slopeCost μ) t) ω π
    (∀ᵐ ω ∂P, ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), adm ω x y π ∧
      ∀ (x' y' : Vertex 1) (π' : (latticeGraph 1).Walk x' y'), adm ω x' y' π' →
        val ω x y π ≤ val ω x' y' π') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n)
      ({ω | ∃ (x y x' y' z z' : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (π' : (latticeGraph 1).Walk x' y'),
        adm ω x y π ∧ adm ω x' y' π' ∧
        (∀ (x'' y'' : Vertex 1) (π'' : (latticeGraph 1).Walk x'' y''), adm ω x'' y'' π'' →
          val ω x y π ≤ val ω x'' y'' π'' + lam * scaleR μ n t ∧
          val ω x' y' π' ≤ val ω x'' y'' π'' + lam * scaleR μ n t) ∧
        |lineOffset t h x| ≤ H * scaleW μ n t ∧ |lineOffset t h y| ≤ H * scaleW μ n t ∧
        |lineOffset t h x'| ≤ H * scaleW μ n t ∧ |lineOffset t h y'| ≤ H * scaleW μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π' ≤ H * scaleR μ n t ∧
        z ∈ π.support ∧ z' ∈ π'.support ∧ z.1 = z'.1 ∧
        j₁ * n ≤ ((z.1 - a : ℤ) : ℝ) ∧ ((z.1 - a : ℤ) : ℝ) ≤ j₂ * n ∧
        scaleW μ n t / H < |((z.2 0 - z'.2 0 : ℤ) : ℝ)|} ∩
        visitControlEvent μ t h a n ⌈H ^ (40 : ℕ)⌉₊ H C) ω ≤
      ENNReal.ofReal (H ^ (-d₁)) :=
  separate_of_useful_of_inputs_core h_compare_of_useful h_boxEvent_prob_of_useful h_scaleR_growth
    F hU P hP μ hμ j₁ j₂ hj₁ _hj hj₂ d₁ hd₁ C hC

end FPPCurvature
