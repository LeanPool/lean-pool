/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Powers
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform numerical choices for both applications of the path lemma -/

@[expose] public section
noncomputable section
open Filter
namespace Chowla.Paths

variable {A C N w d σ r ε B a γ : ℝ} {m k : ℕ}

/-- A fixed power gap absorbs every fixed constant. -/
theorem absorb {p q : ℝ} (hpq : p < q) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, a * N ^ p ≤ N ^ q := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually (eventually_ge_atTop a)] with N hN h
  change a ≤ N ^ (q - p) at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N ^ p)).trans ?_
  rw [← Real.rpow_add hN, sub_add_cancel]

/-- Uniformity in d and σ, including parameters that depend on N. -/
theorem PowerBound.absorb {f : ℝ → ℝ → ℝ} (h : PowerBound A k m f)
    (hg : a * m < γ) :
    ∀ᶠ N : ℝ in atTop, ∀ d σ, Range A k d σ → N ^ (-a) ≤ 8 * d → N ^ (-γ) ≤ f d σ := by
  obtain ⟨b, hb, hf⟩ := h
  have he : -γ < -a * (m : ℝ) := by linarith
  filter_upwards [eventually_gt_atTop 0,
    Chowla.Paths.absorb he ((8 : ℝ) ^ m / b)] with N hN h
  intro d σ hR hd
  rw [Real.rpow_mul_natCast hN.le] at h
  have hh := h.trans (pow_le_pow_left₀ (by positivity : 0 ≤ N ^ (-a)) hd m)
  rw [div_mul_eq_mul_div, div_le_iff₀ hb, mul_pow] at hh
  refine le_trans ?_ (hf _ _ hR)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (8 : ℝ) ^ m)
  linarith

theorem admissible_of_capacity (hc : 0 < C) (hA : 0 < A) (hR : Range A k d σ)
    (hr : 0 < r) (hε : 0 ≤ ε) (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4)
    (hw : w ≤ B) (hb : r ^ 2 ≤ B) (hcap : B ≤ capacity C d σ) :
    Admissible w C ε d σ r B := by
  simp only [capacity, le_min_iff] at hcap
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcap
  have hh : 0 < σ := (mul_pos hA (pow_pos hR.dpos k)).trans_le hR.sig
  have hd : d ^ 2 ≤ d := by nlinarith [hR.dle, hR.dpos]
  have h6 := (le_div_iff₀ (show 0 < 64 * C by positivity)).mp h2
  have h7 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp h5
  have h8 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 64 * C by positivity)
  refine ⟨hR.dpos, hh, hr, hb.trans h1, ?_, he, he', ?_, hw.trans h3, ?_, ?_, ?_⟩
  · linarith
  · unfold reachScale at h6
    linarith
  · linarith
  · linarith
  · linarith

/-- The spectral, per-stage and cumulative error scales. -/
def spectralError (N : ℝ) := N ^ (-(1 : ℝ) / 3)
/-- Eigenvalue cutoff for the spectral truncation. -/
def spectralCut (N : ℝ) := N ^ (-(1 : ℝ) / 24)
/-- Power loss allowed at a single stage. -/
def stageLoss (N : ℝ) := N ^ (-(1 : ℝ) / 20000)
/-- Power loss allowed over the full iteration. -/
def totalLoss (N : ℝ) := N ^ (-(1 : ℝ) / 40000)

theorem eventually_admissible (hc : 0 < C) (hA : 0 < A) (k : ℕ)
    (ha : a * ((48 + 16 * k : ℕ) : ℝ) < 1 / 40000) :
    ∀ᶠ N : ℝ in atTop, ∀ w d σ, w ≤ N⁻¹ → Range A k d σ → N ^ (-a) ≤ 8 * d →
      Admissible w C (spectralError N) d σ (spectralCut N) (totalLoss N) := by
  have hcap := (bound_capacity hA k hc).absorb ha
  have h₁ := absorb (show -(1 : ℝ) / 3 < -(1 : ℝ) / 24 * (2 : ℕ) by norm_num) 2
  have h₂ := absorb (show -(1 : ℝ) / 3 < -(1 : ℝ) / 24 * (4 : ℕ) by norm_num) (8 * C)
  filter_upwards [eventually_ge_atTop 1, hcap, h₁, h₂] with N hN hcap' h₁' h₂'
  intro w d σ hw hR hd
  have hp : 0 < N := zero_lt_one.trans_le hN
  rw [Real.rpow_mul_natCast hp.le] at h₁' h₂'
  have hw' : N⁻¹ ≤ totalLoss N := by
    unfold totalLoss
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hb : spectralCut N ^ 2 ≤ totalLoss N := by
    unfold spectralCut totalLoss
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  exact admissible_of_capacity hc hA hR (by unfold spectralCut; positivity)
    (by unfold spectralError; positivity) h₁' h₂' (hw.trans hw') hb
    (by simpa only [totalLoss, neg_div] using hcap' d σ hR hd)

/-- The number of lifts is the integer part of (log Y)^10. A power
400000 lower bound for the cardinality suffices. -/
theorem lift_count {Y : ℝ} (hN : 0 < N) (hY : 0 ≤ Real.log Y)
    (hl : Real.log Y ^ 400000 ≤ N) :
    (⌊Real.log Y ^ 10⌋₊ : ℝ) * stageLoss N ≤ totalLoss N := by
  have hh : Real.log Y ^ 10 ≤ N ^ ((1 : ℝ) / 40000) := by
    have hf := Real.rpow_le_rpow (pow_nonneg hY 400000) hl (show (0 : ℝ) ≤ 1 / 40000 by norm_num)
    rw [← Real.rpow_natCast_mul hY, show ((400000 : ℕ) : ℝ) * (1 / 40000) = (10 : ℕ) by norm_num,
      Real.rpow_natCast] at hf
    exact hf
  have h := (Nat.floor_le (pow_nonneg hY 10)).trans hh
  unfold stageLoss totalLoss
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N ^ (-(1 : ℝ) / 20000))).trans ?_
  rw [← Real.rpow_add hN, show (1 : ℝ) / 40000 + -1 / 20000 = -1 / 40000 by norm_num]

end Chowla.Paths
