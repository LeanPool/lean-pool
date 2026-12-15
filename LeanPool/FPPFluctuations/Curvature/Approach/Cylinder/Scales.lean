/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Grid
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Scale comparisons and the polynomial schedules in pl:4119–4133. -/

public section

namespace FPPCurvature

open CurvatureVariance Filter Set
open scoped Topology

theorem cylinder_ceil_bounds {x : ℝ} (hx : 1 ≤ x) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ 2 * x :=
  ⟨Nat.le_ceil _, by linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hx), hx]⟩

theorem cylinder_power_ceil {H : ℝ} (hH : 1 ≤ H) (G : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    {r : ℝ} (hr : r ≤ G * γ) : H ^ r ≤ (⌈H ^ G⌉₊ : ℝ) ^ γ := by
  calc
    _ ≤ H ^ ((G : ℝ) * γ) := Real.rpow_le_rpow_of_exponent_le hH hr
    _ = (H ^ G) ^ γ := Real.rpow_natCast_mul (zero_le_one.trans hH) G γ
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hγ

private theorem cylinder_ratio_bounds {c x J Q q : ℝ} (hc : 0 < c) (hJ : 1 ≤ J) (hq : 0 < q)
    (hx : J ^ (40 : ℕ) ≤ x) (hx' : x ≤ 4 * J ^ (40 : ℕ))
    (hlo : c * x ^ (1 / 10 : ℝ) * q ≤ Q) (hhi : Q ≤ Real.sqrt x * q) :
    c * J ^ (4 : ℕ) * q ≤ Q ∧ Q ≤ 2 * J ^ (20 : ℕ) * q := by
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hj : (J ^ (40 : ℕ)) ^ (1 / 10 : ℝ) = J ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast_mul hJ₀]
    norm_num
  have h₁ := Real.rpow_le_rpow (pow_nonneg hJ₀ 40) hx (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  rw [hj] at h₁
  refine ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hc.le) hq.le).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right ?_ hq.le)⟩
  have he : (2 * J ^ (20 : ℕ)) ^ 2 = 4 * J ^ (40 : ℕ) := by
    rw [mul_pow, ← pow_mul]; norm_num
  simpa only [Real.sqrt_sq (show 0 ≤ 2 * J ^ (20 : ℕ) by positivity)] using
    Real.sqrt_le_sqrt (hx'.trans_eq he.symm)

theorem cylinder_fine_scales {H J C c Q q x : ℝ} {M n : ℕ}
    (hH : 1 ≤ H) (hJ : H ≤ J) (_hC : 0 < C) (hc : 0 < c)
    (hbig₁ : 10 / c ≤ J) (hbig₂ : 10 * C / c ≤ J) (hbig₃ : 100 * C ≤ J)
    (hQ : 0 < Q) (hq : 0 < q)
    (hM : J ^ (40 : ℕ) ≤ (M : ℝ)) (hMx : (M : ℝ) ≤ x)
    (hx' : x ≤ 4 * J ^ (40 : ℕ))
    (hlo : c * x ^ (1 / 10 : ℝ) * q ≤ Q) (hhi : Q ≤ Real.sqrt x * q)
    (hn : 1 ≤ n) {v : ℝ} (hv : 0 ≤ v)
    (hv' : 40 * ((n : ℝ) * J ^ (20 : ℕ)) * v ≤ 1) :
    let R := Q ^ 2 / (10 * J * q ^ 2)
    let d := q / (20 * Real.sqrt n)
    1 ≤ R ∧ R ≤ J ^ (40 : ℕ) ∧ C * H * Q ≤ R * q ∧
    0 < d ∧ v * Q ≤ d ∧
    C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * Q ^ 2 ≤ Q ^ 2 / (100 * J) := by
  intro R d
  have hJ₁ := hH.trans hJ
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ₁
  have hQq := cylinder_ratio_bounds hc hJ₁ hq (hM.trans hMx) hx' hlo hhi
  have hqR : R * q = Q ^ 2 / (10 * J * q) := by dsimp only [R]; field_simp
  have hJn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : Real.sqrt n ≤ (n : ℝ) := by
    refine Real.sqrt_le_left (zero_le_one.trans hJn) |>.mpr ?_
    nlinarith only [mul_le_mul_of_nonneg_left hJn (show (0 : ℝ) ≤ n by positivity)]
  have hsqrt₀ : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos (zero_lt_one.trans_le hJn)
  have hcJ : 10 ≤ c * J := by simpa [mul_comm] using (div_le_iff₀ hc).mp hbig₁
  have hCJ : 10 * C ≤ c * J := by simpa [mul_comm] using (div_le_iff₀ hc).mp hbig₂
  have hJpow : J ^ (2 : ℕ) ≤ J ^ (4 : ℕ) := pow_le_pow_right₀ hJ₁ (by decide)
  have hJq : 10 * J * q ≤ Q := by
    apply le_trans _ hQq.1
    apply mul_le_mul_of_nonneg_right _ hq.le
    have hh := mul_le_mul_of_nonneg_right hcJ hJ₀.le
    exact (by nlinarith only [hh] : 10 * J ≤ c * J ^ (2 : ℕ)).trans
      (mul_le_mul_of_nonneg_left hJpow hc.le)
  have hcost : 10 * J * q * (C * H) ≤ Q := by
    apply le_trans _ hQq.1
    calc
      _ = 10 * C * (H * J) * q := by ring
      _ ≤ (c * J) * (J * J) * q := by gcongr
      _ ≤ c * J ^ (4 : ℕ) * q := by
        rw [show (c * J) * (J * J) = c * J ^ (3 : ℕ) by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ₁ (show (3 : ℕ) ≤ 4 by decide)) hc.le)
            hq.le
  have hpow : (J ^ (40 : ℕ)) ^ (1 / 10 : ℝ) = J ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast_mul hJ₀.le]; norm_num
  have hmodp : J ^ (4 : ℕ) ≤ (M : ℝ) ^ (1 / 10 : ℝ) :=
    hpow ▸ Real.rpow_le_rpow (by positivity) hM (by norm_num)
  have hmod' : (100 * C) * (H * J) ≤ (M : ℝ) ^ (1 / 10 : ℝ) := by
    apply le_trans _ hmodp
    calc
      _ ≤ J * (J * J) := by gcongr
      _ = J ^ (3 : ℕ) := by ring
      _ ≤ _ := pow_le_pow_right₀ hJ₁ (by decide)
  have hmpos : (0 : ℝ) < M := (pow_pos hJ₀ _).trans_le hM
  refine ⟨?_, ?_, ?_, by dsimp only [d]; positivity, ?_, ?_⟩
  · dsimp only [R]
    apply (le_div_iff₀ (by positivity)).mpr
    have hqQ : q ≤ Q := calc
      q = 1 * q := (one_mul _).symm
      _ ≤ (10 * J) * q := mul_le_mul_of_nonneg_right (by linarith only [hJ₁]) hq.le
      _ ≤ Q := hJq
    calc
      _ = (10 * J * q) * q := by ring
      _ ≤ Q * Q := mul_le_mul hJq hqQ hq.le hQ.le
      _ = _ := by ring
  · dsimp only [R]
    apply (div_le_iff₀ (by positivity)).mpr
    have h₁ := pow_le_pow_left₀ hQ.le hQq.2 2
    rw [mul_pow, mul_pow, ← pow_mul, show 20 * 2 = 40 by decide] at h₁
    exact h₁.trans (by
      have hh := mul_le_mul_of_nonneg_right hJ₁ (show 0 ≤ J ^ (40 : ℕ) * q ^ 2 by positivity)
      nlinarith only [hh, show 0 ≤ J ^ (40 : ℕ) * q ^ 2 by positivity])
  · rw [hqR, le_div_iff₀ (by positivity)]
    calc
      _ = (10 * J * q * (C * H)) * Q := by ring
      _ ≤ _ := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hcost hQ.le
  · dsimp only [d]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (v * (2 * J ^ (20 : ℕ) * q)) * (20 * (n : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQq.2 hv)
          (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) (by positivity) (by positivity)
      _ = (40 * ((n : ℝ) * J ^ (20 : ℕ)) * v) * q := by ring
      _ ≤ q := by simpa using mul_le_mul_of_nonneg_right hv' hq.le
  · rw [Real.rpow_neg hmpos.le, le_div_iff₀ (by positivity)]
    calc
      _ = ((100 * C) * (H * J)) * ((M : ℝ) ^ (1 / 10 : ℝ))⁻¹ * Q ^ 2 := by ring
      _ ≤ 1 * Q ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rwa [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hmpos _)]
      _ = _ := one_mul _

theorem cylinder_coarse_scales {H J C Q q : ℝ} {n : ℕ} (hH : 18 ≤ H) (hn : 1 ≤ n)
    (hC : 0 < C) (hCH : 5 * C ≤ H) (hQ : 0 < Q) (hq : 0 < q)
    (hhi : Q ≤ Real.sqrt (18 * H) * q)
    {γ : ℝ} (hγ : H ^ (3 : ℕ) ≤ (n : ℝ) ^ γ) (hJ : 18 * H * (n : ℝ) ^ 2 ≤ J) :
    H * Q ^ 2 ≤ (n : ℝ) ^ γ * q ^ 2 ∧ C * H * Q ≤ (n : ℝ) ^ γ * q ∧
    Q ^ 2 / J ≤ q ^ 2 / (n : ℝ) ^ 2 := by
  have hH₀ : 0 < H := by linarith
  have hsq := pow_le_pow_left₀ hQ.le hhi 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hroot : Real.sqrt (18 * H) ≤ 5 * H := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [hH₀, mul_le_mul_of_nonneg_right hH hH₀.le]
  have hQr : Q ≤ 5 * H * q := hhi.trans (mul_le_mul_of_nonneg_right hroot hq.le)
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ H * (18 * H * q ^ 2) := mul_le_mul_of_nonneg_left hsq hH₀.le
      _ ≤ H ^ (3 : ℕ) * q ^ 2 := by
        calc
          _ = (18 * H ^ (2 : ℕ)) * q ^ 2 := by ring
          _ ≤ (H * H ^ (2 : ℕ)) * q ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH (sq_nonneg _)) (sq_nonneg _)
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hγ (sq_nonneg _)
  · calc
      _ ≤ C * H * (5 * H * q) := by gcongr
      _ = (5 * C) * H ^ (2 : ℕ) * q := by ring
      _ ≤ H ^ (3 : ℕ) * q := by rw [pow_succ H 2, mul_comm (H ^ (2 : ℕ)) H]; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hγ hq.le
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) ^ 2 := pow_pos hnR _
    have hJ₀ := (show 0 < 18 * H * (n : ℝ) ^ 2 by positivity).trans_le hJ
    apply (div_le_div_iff₀ hJ₀ hn0).mpr
    calc
      _ ≤ (18 * H * q ^ 2) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq hn0.le
      _ = (18 * H * (n : ℝ) ^ 2) * q ^ 2 := by ring
      _ ≤ _ := by simpa only [mul_comm (q ^ 2) J] using mul_le_mul_of_nonneg_right hJ (sq_nonneg _)

/-- Exponential errors times fixed polynomial counts fit the cylinder error bound. -/
theorem cylinder_exp_error {c A : ℝ} (hc : 0 < c) (p : ℕ) :
    ∀ᶠ H : ℝ in atTop, A * (H ^ p * Real.exp (-(c * H))) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) c hc).const_mul A
  rw [mul_zero] at ht
  simpa only [Real.rpow_natCast, neg_mul] using (ht.eventually_le_const (by norm_num : (0 : ℝ) < 1))

end FPPCurvature
