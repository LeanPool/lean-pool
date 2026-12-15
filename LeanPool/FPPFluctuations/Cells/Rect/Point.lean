/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Induction.Tools
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.OsTools
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Os.Power
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Point costs in the trial-scale window for rectangles

The envelope handles lengths up to the reference scale. Above it, the chain
estimate gives a uniform exponential moment for every fixed upper ratio.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.Cells

open Record
open IsotropicVariance.Paper.Proofs.Profiles

universe u

private theorem rect_exponent_pos : 0 < rhoExp := by norm_num [rhoExp]

theorem rect_trialQ_one_le {X : Setting.{u} 1} {L A s : ℝ} (h : TrialScale X L A)
    (hs : 1 ≤ s) : 1 ≤ trialQ L A s := by
  have hL : 0 < L := zero_lt_one.trans_le h.1
  have hsL : 0 ≤ s / L := div_nonneg (zero_le_one.trans hs) hL.le
  calc
    1 ≤ s ^ rhoExp := Real.one_le_rpow hs rect_exponent_pos.le
    _ = (s / L) ^ rhoExp * L ^ rhoExp := by
      rw [← Real.mul_rpow hsL hL.le, div_mul_cancel₀ _ hL.ne']
    _ ≤ trialQ L A s := mul_le_mul_of_nonneg_left h.2.1 (Real.rpow_nonneg hsL _)

theorem rect_trialQ_mono {X : Setting.{u} 1} {L A a b : ℝ} (h : TrialScale X L A)
    (ha : 0 ≤ a) (hab : a ≤ b) : trialQ L A a ≤ trialQ L A b := by
  have hL : 0 ≤ L := zero_le_one.trans h.1
  unfold trialQ
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (div_nonneg ha hL) (div_le_div_of_nonneg_right hab hL)
      rect_exponent_pos.le) ((Real.rpow_nonneg hL _).trans h.2.1)

theorem rect_trialQ_mul {X : Setting.{u} 1} {L A k s : ℝ} (h : TrialScale X L A)
    (hk : 0 ≤ k) (hs : 0 ≤ s) :
    trialQ L A (k * s) = k ^ rhoExp * trialQ L A s := by
  rw [trialQ, mul_div_assoc, Real.mul_rpow hk (div_nonneg hs (zero_le_one.trans h.1)),
    mul_assoc, trialQ]

private theorem rect_isOs_axis_below (X : Setting.{u} 1) {L A s : ℝ} (h : TrialScale X L A)
    (hs : 1 ≤ s) (hsL : s ≤ L) :
    Cited.IsOs X.P 1 (2 * trialQ L A s) (fun ω => |X.TRV s ω - s|) := by
  let Y : X.Ω → ℝ := fun ω => |X.TRV s ω - s|
  let S : Set ℝ := {b | 0 < b ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω / b)) ∂X.P ≤ 2}
  have hY := Proofs.Induction.aemeasurable_abs_TRV_sub X s
  obtain ⟨K, hK, hdet⟩ := Proofs.Induction.abs_TRV_sub_le X
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let b₀ := K * s / Real.log 2
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hb₀os := isOs_const (P := X.P) (c := K * s) hb₀
    (by dsimp [b₀]; rw [div_mul_cancel₀ _ hlog.ne'])
  have hy₀ := hb₀os.mono zero_le_one hb₀ hY (ae_of_all _ (hdet s hs₀.le))
  have hS : S.Nonempty := ⟨b₀, hb₀, by
    simpa only [Y, Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using hy₀.2⟩
  have hlt : sInf S < 2 * trialQ L A s :=
    (h.2.2 s hs hsL).trans_lt (by linarith only [rect_trialQ_one_le h hs])
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hS hlt
  have hbos : Cited.IsOs X.P 1 b Y := ⟨hY, by
    simpa only [Y, Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using hb.2⟩
  exact hbos.mono_scale zero_le_one hb.1 hba.le

/-- All point errors up to a fixed multiple of the reference length have a common
Orlicz-scale factor. The chain moment is needed only for lengths above the reference. -/
theorem rect_isOs_point_of_chain (m M R : ℝ)
    (chain : ∃ θ C : ℝ, 0 < θ ∧ ∀ (X : Setting.{u} 1)
      (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ),
      TrialScale X L A → ∀ (k : ℕ), 1 ≤ k → ∀ l : ℝ, (k : ℝ) * L ≤ l → l ≤ 2 * k * L →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.TRV l ω - l| / A)) ∂X.P ≤ ENNReal.ofReal (C ^ k)) :
    ∃ G : ℝ, 2 ≤ G ∧ ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
      (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), TrialScale X L A →
      ∀ p q : Pt 1, 1 ≤ dist p q → dist p q ≤ R * L →
        Cited.IsOs X.P 1 (G * trialQ L A (dist p q))
          (fun ω => |X.passTime ω p q - dist p q|) := by
  obtain ⟨θ, C, hθ, hchain⟩ := chain
  let K := ⌈R⌉₊
  let B := max 1 |C| ^ K
  let r := max 1 (Real.logb 2 B)
  have hB : 1 ≤ B := one_le_pow₀ (le_max_left _ _)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hr : 1 ≤ r := le_max_left _ _
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hBr : ENNReal.ofReal B ≤ (2 : ℝ≥0∞) ^ r := by
    rw [← show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (x := 2) (by norm_num) hr₀.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      B = (2 : ℝ) ^ Real.logb 2 B := (Real.rpow_logb (by norm_num) (by norm_num) hB₀).symm
      _ ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
  let G := max 2 (r / θ)
  refine ⟨G, le_max_left _ _, fun X hn hm hρ L A htrial p q hs hR => ?_⟩
  let s := dist p q
  have hL : 0 < L := zero_lt_one.trans_le htrial.1
  have hA : 0 < A := (Real.rpow_pos_of_pos hL _).trans_le htrial.2.1
  have hQ : 0 < trialQ L A s := zero_lt_one.trans_le (rect_trialQ_one_le htrial hs)
  apply isOs_passTime_of_TRV le_rfl (f := fun z => |z - s|) (by fun_prop) p q
  by_cases hsL : s ≤ L
  · exact (rect_isOs_axis_below X htrial hs hsL).mono_scale zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ.le)
  · let k := ⌊s / L⌋₊
    have hk : 1 ≤ k := Nat.floor_pos.mpr (by rw [le_div_iff₀ hL, one_mul]; exact le_of_not_ge hsL)
    have hkn : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlo : (k : ℝ) * L ≤ s :=
      (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg dist_nonneg hL.le))
    have hhi : s ≤ 2 * (k : ℝ) * L := by
      apply (div_le_iff₀ hL).mp
      exact (Nat.lt_floor_add_one _).le.trans (by linarith only [hkn])
    have hkK : k ≤ K :=
      Nat.floor_le_of_le (((div_le_iff₀ hL).mpr hR).trans (Nat.le_ceil _))
    have hCB : C ^ k ≤ B := calc
      C ^ k ≤ |C ^ k| := le_abs_self _
      _ = |C| ^ k := abs_pow _ _
      _ ≤ B := (pow_le_pow_left₀ (abs_nonneg C) (le_max_right 1 |C|) k).trans
        (pow_le_pow_right₀ (le_max_left 1 |C|) hkK)
    have hmoment := (hchain X hn hm hρ L A htrial k hk s hlo hhi).trans
      ((ENNReal.ofReal_le_ofReal hCB).trans hBr)
    have hnorm := Infra.Os.isOs_of_exp_moment_le (s := 1) (θ := A / θ) (r := r)
      (by norm_num) (div_pos hA hθ) hr (Proofs.Induction.aemeasurable_abs_TRV_sub X s)
      (by simpa only [Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ)), div_div_eq_mul_div,
        mul_comm _ θ] using hmoment)
    have hAQ : A ≤ trialQ L A s := by
      have h := rect_trialQ_mono htrial hL.le (le_of_not_ge hsL)
      simpa only [trialQ, div_self hL.ne', Real.one_rpow, one_mul] using h
    apply hnorm.mono_scale zero_le_one (by positivity)
    simp only [div_one, Real.rpow_one]
    rw [show r * (A / θ) = (r / θ) * A by ring]
    exact mul_le_mul (le_max_right _ _) hAQ hA.le (by dsimp only [G]; positivity)

end FPPFluctuations.Cells
