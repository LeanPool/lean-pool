/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Radii
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale comparisons for the renewal cylinder at a dyadic radius. -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem renew_eventually_scale_separation (μ : PtNorm 1) (c A lam₁ lam₂ υ : ℝ)
    (hc : 0 < c) (hlam : lam₂ < 1 / 20) (hυ : 0 < υ) (T₀ ρ₁ : ℕ)
    (hg : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ,
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((ρ * k ^ 19 : ℕ) : ℝ) →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      let L := k ^ 19
      let n : ℝ := (k ^ 20 : ℕ)
      let r : ℝ := (ρ * L : ℕ)
      let s : ℝ := ((T₀ + 2) * ρ * L : ℕ)
      1 ≤ L ∧ 1 ≤ ρ ∧ ρ₁ ≤ ρ ∧ 1 ≤ scaleW μ r t ∧
      Real.log n ^ A * scaleR μ L t ≤ scaleR μ r t ∧
      c * scaleR μ r t ≤ scaleR μ s t ∧
      scaleW μ s t ≤ ((T₀ : ℝ) + 2) * scaleW μ r t ∧
      ((3 * (T₀ : ℝ) + 6) * r) ≤ n ^ (1 - lam₁ + υ) := by
  let δ : ℝ := 1 / 20 - lam₂
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨klog, hlog⟩ := encounter_eventually_log_slack A (δ / 10) c (by positivity) hc
  have hTend : Tendsto (fun k : ℕ => ((k ^ 20 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Real.rpow_natCast, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < (20 : ℕ) by norm_num)).comp
        tendsto_natCast_atTop_atTop
  have hpow (α : ℝ) (hα : 0 < α) (M : ℝ) :
      ∃ k₀ : ℕ, ∀ k ≥ k₀, M ≤ ((k ^ 20 : ℕ) : ℝ) ^ α :=
    eventually_atTop.mp ((tendsto_rpow_atTop hα).comp hTend |>.eventually_ge_atTop M)
  obtain ⟨kρ, hρ⟩ := hpow δ hδ ρ₁
  obtain ⟨kT, hT⟩ := hpow υ hυ (3 * (T₀ : ℝ) + 6)
  obtain ⟨kW, hW⟩ := hpow ((1 - lam₂) * (1 / 4)) (by linarith) c⁻¹
  refine ⟨max 2 (max klog (max kρ (max kT kW))), ?_⟩
  intro k hk t ht ρ hr₀ hr₁
  dsimp only
  let L : ℕ := k ^ 19
  let n : ℝ := (k ^ 20 : ℕ)
  let r : ℝ := (ρ * L : ℕ)
  let s : ℝ := ((T₀ + 2) * ρ * L : ℕ)
  simp only [max_le_iff] at hk
  obtain ⟨hk, hkl, hkρ, hkT, hkW⟩ := hk
  have hkpos : 0 < k := by omega
  have hn : 1 ≤ n := by
    change (1 : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ)
    exact_mod_cast (Nat.one_le_pow 20 k (by omega))
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hL : 1 ≤ L := Nat.one_le_pow 19 k (by omega)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans_le hLr
  have hr_eq : r = (ρ : ℝ) * L := Nat.cast_mul _ _
  have hs_eq : s = ((T₀ : ℝ) + 2) * r := by
    simp only [s, r, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc]
  have hTL : (1 : ℝ) ≤ (T₀ : ℝ) + 2 := by
    have h : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg _
    linarith only [h]
  have hρr : n ^ δ ≤ (ρ : ℝ) := by
    apply le_of_mul_le_mul_right _ hLpos
    rw [← hr_eq, encounter_layer_eq_rpow hkpos, ← Real.rpow_add hn₀]
    convert hr₀ using 2
    dsimp only [δ]
    ring
  have hρone : (1 : ℝ) ≤ ρ := (Real.one_le_rpow hn hδ.le).trans hρr
  have hLr' : (L : ℝ) ≤ r := by rw [hr_eq]; exact le_mul_of_one_le_left hLpos.le hρone
  have hrpos : 0 < r := hLpos.trans_le hLr'
  have hrs : r ≤ s := by rw [hs_eq]; exact le_mul_of_one_le_left hrpos.le hTL
  obtain ⟨hlo, _, _⟩ := hg t ht L r hLr hLr'
  obtain ⟨hls, hus, _⟩ := hg t ht r s (hLr.trans hLr') hrs
  obtain ⟨_, _, hqr⟩ := hg t ht r r (hLr.trans hLr') le_rfl
  have hratio : r / L = ρ := by rw [hr_eq, mul_div_cancel_right₀ _ hLpos.ne']
  have hratio' : s / r = (T₀ : ℝ) + 2 := by rw [hs_eq, mul_div_cancel_right₀ _ hrpos.ne']
  have hcoef : Real.log n ^ A ≤ c * (r / L) ^ (1 / 10 : ℝ) := by
    have h := hlog k hkl
    change Real.log n ^ A ≤ c * n ^ (δ / 10) at h
    rw [show δ / 10 = δ * (1 / 10) by ring, Real.rpow_mul hn₀.le] at h
    rw [hratio]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hn₀.le δ) hρr (by
      norm_num : (0 : ℝ) ≤ 1 / 10)) hc.le)
  have hQr : 1 ≤ scaleR μ r t := by
    have hpow' := Real.rpow_le_rpow (Real.rpow_nonneg hn₀.le _) hr₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul hn₀.le] at hpow'
    have h := (hW k hkW).trans hpow'
    have he := mul_le_mul_of_nonneg_left h hc.le
    rw [mul_inv_cancel₀ hc.ne'] at he
    exact he.trans hqr
  refine ⟨hL, by exact_mod_cast hρone, by exact_mod_cast (hρ k hkρ).trans hρr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scaleW]
    nlinarith only [hQr]
  · have hqL : 0 ≤ scaleR μ L t := Real.sSup_nonneg fun _ hx => hx.1.le
    exact (mul_le_mul_of_nonneg_right hcoef hqL).trans hlo
  · rw [hratio'] at hls
    have hb := Real.one_le_rpow hTL (by norm_num : (0 : ℝ) ≤ 1 / 10)
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hb) (zero_le_one.trans
      hQr)).trans hls
  · rw [hratio'] at hus
    have hq : 0 ≤ scaleR μ s t := Real.sSup_nonneg fun _ hx => hx.1.le
    have hh := pow_le_pow_left₀ hq hus 2
    simpa only [scaleW, mul_pow, Real.sq_sqrt (zero_le_one.trans hTL)] using hh
  · calc
      _ ≤ n ^ υ * n ^ (1 - lam₁) := mul_le_mul (hT k hkT) hr₁ hrpos.le (by positivity)
      _ = _ := by rw [← Real.rpow_add hn₀]; congr 1; ring

end FPPCurvature
