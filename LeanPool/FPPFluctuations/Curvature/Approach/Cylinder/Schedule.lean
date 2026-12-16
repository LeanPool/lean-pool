/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Scales
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Grid
import Mathlib.Tactic.Linarith

/-! Rounding and the size bounds for the fine and coarse grids. -/

public section

namespace FPPCurvature

private theorem cylinder_large_power {H A : ℝ} (hH : 1 ≤ H) (hA : A ≤ H) {a Γ : ℕ} (ha : a < Γ) :
    A * H ^ a ≤ H ^ Γ := by
  calc
    _ ≤ H * H ^ a := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = H ^ (a + 1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hH ha

theorem cylinder_schedule {H Ct : ℝ} {m L G D Γ N n₀ nt₀ : ℕ}
    (hH : 100 ≤ H) (hN : 1 ≤ N) (hNH : (8 * N : ℝ) ≤ H) (hCt : 0 < Ct)
    (hCtH : 72 * Ct ≤ H) (hn₀ : (n₀ : ℝ) ≤ H) (hnt₀ : (nt₀ : ℝ) ≤ H)
    (hG : 1 ≤ G) (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hΓ₁ : (2 * G + 3) * (40 + D) < Γ) (hΓ₂ : 2 * G + 1 < Γ)
    (hm : H ^ Γ ≤ (m : ℝ)) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ H ^ (-(Γ : ℝ))) :
    let J := H ^ (2 * G + 3 : ℕ)
    let M := ⌈J ^ (40 : ℕ)⌉₊
    let n := ⌈J ^ D⌉₊
    let Mt := ⌈8 * H⌉₊
    let nt := ⌈H ^ G⌉₊
    H ≤ J ∧ 2 ≤ M ∧ 2 * M ≤ m ∧ 0 < Mt ∧ 2 * Mt ≤ m ∧
    n₀ ≤ n ∧ nt₀ ≤ nt ∧ 1 ≤ n ∧ 1 ≤ nt ∧ N * n ≤ m / M ∧
    Ct * (nt : ℝ) ^ 2 ≤ (((m / Mt) * L : ℕ) : ℝ) ∧ (Mt : ℝ) ≤ 9 * H ∧
    18 * H * (nt : ℝ) ^ 2 ≤ J ∧ 40 * ((n : ℝ) * J ^ (20 : ℕ)) * v ≤ 1 := by
  intro J M n Mt nt
  have hH₁ : 1 ≤ H := by linarith
  have ha : 1 ≤ 2 * G + 3 := by omega
  have hHJ : H ≤ J := by simpa only [pow_one] using pow_le_pow_right₀ hH₁ ha
  have hJ₁ := hH₁.trans hHJ
  have hMlo : J ^ (40 : ℕ) ≤ (M : ℝ) := Nat.le_ceil _
  have hMhi := (cylinder_ceil_bounds (one_le_pow₀ hJ₁ (n := 40))).2
  have hnhi : (n : ℝ) ≤ 2 * J ^ D := (cylinder_ceil_bounds (one_le_pow₀ hJ₁)).2
  have hntHi : (nt : ℝ) ≤ 2 * H ^ G := (cylinder_ceil_bounds (one_le_pow₀ hH₁)).2
  have hnH : H ≤ (n : ℝ) := hHJ.trans ((by simpa only [pow_one] using pow_le_pow_right₀ hJ₁ hD
    : J ≤ J ^ D).trans (Nat.le_ceil _))
  have hntH : H ≤ (nt : ℝ) := (by simpa only [pow_one] using pow_le_pow_right₀ hH₁ hG
    : H ≤ H ^ G).trans (Nat.le_ceil _)
  have hMtHi : (Mt : ℝ) ≤ 9 * H := by
    have hh := Nat.ceil_lt_add_one (a := 8 * H) (by positivity)
    linarith only [hh, hH₁]
  have hMtLo : 8 * H ≤ (Mt : ℝ) := Nat.le_ceil _
  have hMtPos : 0 < Mt := by exact_mod_cast (show (0 : ℝ) < Mt by linarith only [hMtLo, hH])
  have hM : 2 ≤ M := by
    have hJ40 : J ≤ J ^ (40 : ℕ) := by
      simpa only [pow_one] using pow_le_pow_right₀ hJ₁ (show 1 ≤ 40 by decide)
    exact_mod_cast ((show (2 : ℝ) ≤ H by linarith).trans (hHJ.trans (hJ40.trans hMlo)))
  have hn₁ : 1 ≤ n := by exact_mod_cast hH₁.trans hnH
  have hnt₁ : 1 ≤ nt := by exact_mod_cast hH₁.trans hntH
  have hfine : 2 * M * (N * n) ≤ m := by
    have hmul : (2 * M : ℝ) * (N * n) ≤ (8 * N) * H ^ ((2 * G + 3) * (40 + D) : ℕ) := calc
      _ ≤ (2 * (2 * J ^ (40 : ℕ))) * (N * (2 * J ^ D)) := by gcongr
      _ = _ := by dsimp only [J]; rw [pow_mul, pow_add]; ring
    exact_mod_cast (hmul.trans ((cylinder_large_power hH₁ hNH hΓ₁).trans hm))
  have hfineM : 2 * M ≤ m := (Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hn₁)).trans hfine
  have hcoarseM : 2 * Mt ≤ m := by
    have h₁ : 2 * (Mt : ℝ) ≤ H * H ^ (2 * G + 1 : ℕ) := calc
      _ ≤ 18 * H := by linarith only [hMtHi]
      _ ≤ H * H := by gcongr; linarith only [hH]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [pow_one] using pow_le_pow_right₀ hH₁ (show 1 ≤ 2 * G + 1 by omega)
    exact_mod_cast (h₁.trans ((cylinder_large_power hH₁ le_rfl hΓ₂).trans hm))
  obtain ⟨_, _, _, _, hratio, _⟩ := cylinder_bandLengths hMtPos hcoarseM hL
  let l := (m / Mt) * L
  have hlpos : (0 : ℝ) < l := by
    exact_mod_cast Nat.mul_pos ((Nat.le_div_iff_mul_le hMtPos).mpr (by omega)) hL
  have hs : (m : ℝ) ≤ 2 * (Mt : ℝ) * l := by
    have hh := (div_le_iff₀ hlpos).mp hratio
    exact (by exact_mod_cast Nat.le_mul_of_pos_right m hL : (m : ℝ) ≤ (m * L : ℕ)).trans hh
  have hcoarse : Ct * (nt : ℝ) ^ 2 ≤ (l : ℝ) := by
    have hbound : 2 * (Mt : ℝ) * (Ct * (nt : ℝ) ^ 2) ≤ (72 * Ct) * H ^ (2 * G + 1 : ℕ) := calc
      _ ≤ 2 * (9 * H) * (Ct * (2 * H ^ G) ^ 2) :=
        mul_le_mul (by linarith only [hMtHi])
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hntHi 2) hCt.le)
          (by positivity) (by positivity)
      _ = _ := by rw [pow_add, pow_one, pow_mul]; ring
    have hh := hbound.trans ((cylinder_large_power hH₁ hCtH hΓ₂).trans (hm.trans hs))
    exact (mul_le_mul_iff_right₀ (show 0 < 2 * (Mt : ℝ) by positivity)).mp hh
  have hclose : 18 * H * (nt : ℝ) ^ 2 ≤ J := calc
    _ ≤ 18 * H * (2 * H ^ G) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hntHi 2) (by positivity)
    _ = 72 * H ^ (2 * G + 1 : ℕ) := by rw [pow_add, pow_one, pow_mul]; ring
    _ ≤ J := by
      have he : J = H ^ (2 * G + 1 : ℕ) * H ^ (2 : ℕ) := by
        rw [← pow_add]
      have hh := mul_le_mul_of_nonneg_right hH (show 0 ≤ H by positivity)
      have h72 : (72 : ℝ) ≤ H ^ (2 : ℕ) := by nlinarith only [hH, hh]
      rw [he, mul_comm (72 : ℝ)]
      exact mul_le_mul_of_nonneg_left h72 (by positivity)
  have hvn : 40 * ((n : ℝ) * J ^ (20 : ℕ)) * v ≤ 1 := calc
    _ ≤ (80 * H ^ ((2 * G + 3) * (D + 20) : ℕ)) * v := by
      apply mul_le_mul_of_nonneg_right _ hv
      calc
        _ ≤ 40 * ((2 * J ^ D) * J ^ (20 : ℕ)) := by gcongr
        _ = _ := by dsimp only [J]; rw [pow_mul, pow_add]; ring
    _ ≤ H ^ Γ * H ^ (-(Γ : ℝ)) := by
      apply mul_le_mul _ hv' hv (by positivity)
      apply cylinder_large_power hH₁ (by linarith only [hH])
      exact (Nat.mul_le_mul_left _ (show D + 20 ≤ 40 + D by omega)).trans_lt hΓ₁
    _ = 1 := by rw [← Real.rpow_natCast, Real.rpow_neg (by positivity)]; exact mul_inv_cancel₀ (by
      positivity)
  refine ⟨hHJ, hM, hfineM, hMtPos, hcoarseM, by exact_mod_cast hn₀.trans hnH,
    by exact_mod_cast hnt₀.trans hntH, hn₁, hnt₁, ?_, hcoarse, hMtHi, hclose, hvn⟩
  apply (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr
  exact le_trans (by rw [mul_comm (N * n), mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide))
    hfine

theorem cylinder_fine_count_bound {H J A γ : ℝ} {M n K : ℕ} (hH : 1 ≤ H) (hHJ : H ≤ J)
    (hA : 0 ≤ A) (hM : (M : ℝ) ≤ 2 * J ^ (40 : ℕ))
    (hK : (K : ℝ) ≤ 201 * (H * J)) (hn : 1 ≤ n) (hγ : J ^ (43 : ℕ) ≤ (n : ℝ) ^ γ) :
    ((2 * M + 1 : ℕ) : ℝ) * ((2 * K + 1 : ℕ) : ℝ) * (A * (n : ℝ) ^ (-γ)) ≤ 2200 * A / H := by
  have hJ₁ := hH.trans hHJ
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ₁
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hM' : ((2 * M + 1 : ℕ) : ℝ) ≤ 5 * J ^ (40 : ℕ) := by
    push_cast
    linarith only [hM, one_le_pow₀ hJ₁ (n := 40)]
  have hK' : ((2 * K + 1 : ℕ) : ℝ) ≤ 403 * (H * J) := by
    push_cast
    linarith only [hK, one_le_mul_of_one_le_of_one_le hH hJ₁]
  have hpow : (n : ℝ) ^ (-γ) ≤ (J ^ (43 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hn₀.le]
    exact inv_anti₀ (by positivity) hγ
  calc
    _ ≤ (5 * J ^ (40 : ℕ)) * (403 * (H * J)) * (A * (J ^ (43 : ℕ))⁻¹) :=
      mul_le_mul (mul_le_mul hM' hK' (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hpow hA) (by positivity) (by positivity)
    _ = 2015 * A * (H / J ^ (2 : ℕ)) := by field_simp; ring
    _ ≤ 2015 * A * (1 / H) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ (by positivity) hH₀).mpr
      simpa only [pow_two, one_mul] using mul_le_mul hHJ hHJ hH₀.le hJ₀.le
    _ = 2015 * (A / H) := by ring
    _ ≤ 2200 * (A / H) := mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hA hH₀.le)
    _ = _ := by ring

end FPPCurvature
