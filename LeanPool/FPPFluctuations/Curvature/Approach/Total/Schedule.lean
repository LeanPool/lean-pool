/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Scales
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative comparisons at fine radii under the scale-growth estimate. -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem encounter_fine_comparisons (μ : PtNorm 1) {c : ℝ} (hc : 0 < c)
    (growth : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    {β : ℝ} (hβ : 0 < β) (hβ' : 2 * β < 1 / 20) (A Cp Bp : ℝ) (hCp : 0 < Cp) :
    ∃ K : ℝ, 0 < K ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 5 / 4 →
      let n : ℝ := (k ^ 20 : ℕ)
      let L : ℝ := (k ^ 19 : ℕ)
      2 ≤ scaleW μ L t ∧
      (∀ s : ℝ, L ≤ s → scaleW μ L t ≤ c⁻¹ ^ 2 * scaleW μ s t) ∧
      ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (1 / 20 - 2 * β) (1 / 20 - β),
        let r := (2 : ℝ) ^ j * L
        let Pstar := Real.log n ^ A
        let Pends := Cp * Real.log n ^ Bp
        0 < scaleR μ r t ∧ 2 ≤ scaleW μ r t ∧ scaleW μ r t ≤ K * n ∧
        scaleW μ r t ≤ (2 : ℝ) ^ j * scaleW μ L t ∧
        Pstar * scaleR μ L t ≤ scaleR μ r t ∧ Pstar * scaleW μ L t ≤ scaleW μ r t ∧
        Pends * scaleR μ L t ≤ scaleR μ r t ∧ Pends * scaleW μ L t ≤ scaleW μ r t := by
  obtain ⟨K₁, hK₁, hK⟩ := profileCost_scaleR_one_upper μ
  have hL : Tendsto (fun k : ℕ => ((k ^ 19 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Real.rpow_natCast, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < (19 : ℕ) by norm_num)).comp tendsto_natCast_atTop_atTop
  have hbig := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp hL
    |>.const_mul_atTop hc).eventually_ge_atTop (2 : ℝ)
  obtain ⟨k₁, h₁⟩ := encounter_absorb_fine_slack β A 1 (min c (c ^ 2)) hβ one_pos
    (lt_min hc (sq_pos_of_pos hc))
  obtain ⟨k₂, h₂⟩ := encounter_absorb_fine_slack β Bp Cp (min c (c ^ 2)) hβ hCp
    (lt_min hc (sq_pos_of_pos hc))
  refine ⟨K₁ ^ 2, sq_pos_of_pos hK₁, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hbig, eventually_ge_atTop (2 : ℕ), eventually_ge_atTop k₁,
    eventually_ge_atTop k₂] with k hbig hk hk₁ hk₂
  intro t ht
  dsimp only
  let L : ℝ := (k ^ 19 : ℕ)
  let n : ℝ := (k ^ 20 : ℕ)
  have hk₁' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL₁ : 1 ≤ L := by simpa only [L, Nat.cast_pow] using one_le_pow₀ (n := 19) hk₁'
  have hn₁ : 1 ≤ n := by simpa only [n, Nat.cast_pow] using one_le_pow₀ (n := 20) hk₁'
  have hLQ : 2 ≤ scaleR μ L t := hbig.trans (growth t ht L L hL₁ le_rfl).2.2
  have H (s : ℝ) (hs : L ≤ s) : 2 ≤ scaleR μ s t := calc
    _ ≤ c * L ^ (1 / 4 : ℝ) := hbig
    _ ≤ c * s ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) hs (by norm_num)) hc.le
    _ ≤ _ := (growth t ht L s hL₁ hs).2.2
  refine ⟨by dsimp only [scaleW]; nlinarith only [hLQ], ?_, ?_⟩
  · intro s hs
    obtain ⟨hlo, hup, _⟩ := growth t ht L s hL₁ hs
    exact (encounter_scaleW_ratio μ t L s c hc hs (by linarith) (by linarith only [hLQ])
      (by linarith only [H s hs]) hlo hup).2.2
  · intro j hj
    let r := (2 : ℝ) ^ j * L
    have hr : L ≤ r := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
    have hr₁ : 1 ≤ r := hL₁.trans hr
    have hrn : r ≤ n := calc
      _ ≤ n ^ (1 - (1 / 20 - 2 * β)) := (Finset.mem_filter.mp hj).2.2
      _ ≤ n := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁
          (show 1 - (1 / 20 - 2 * β) ≤ 1 by linarith)
    have hQr : 2 ≤ scaleR μ r t := H r hr
    have hQpos : 0 < scaleR μ r t := by linarith only [hQr]
    have hQupper := (growth t ht 1 r le_rfl hr₁).2.1
    have hQupper' : scaleR μ r t ≤ Real.sqrt r * K₁ := by
      rw [div_one] at hQupper
      exact hQupper.trans (mul_le_mul_of_nonneg_left (hK t ht) (Real.sqrt_nonneg _))
    have hWupper : scaleW μ r t ≤ K₁ ^ 2 * n := by
      have hh := pow_le_pow_left₀ hQpos.le hQupper' 2
      rw [mul_pow, Real.sq_sqrt (by linarith)] at hh
      exact hh.trans (by rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hrn (sq_nonneg _))
    obtain ⟨hlo, hup, _⟩ := growth t ht L r hL₁ hr
    have hdiv : r / L = (2 : ℝ) ^ j := mul_div_cancel_right₀ _ (by linarith)
    have hh := encounter_scaleW_ratio μ t L r c hc hr (by linarith)
      (by linarith only [hLQ]) hQpos.le hlo hup
    rw [hdiv] at hlo hh
    have hpair (X : ℝ) (hX : X ≤ min c (c ^ 2) * ((2 : ℝ) ^ j) ^ (1 / 10 : ℝ)) :
        X * scaleR μ L t ≤ scaleR μ r t ∧ X * scaleW μ L t ≤ scaleW μ r t := by
      let d := ((2 : ℝ) ^ j) ^ (1 / 10 : ℝ)
      have hd : 1 ≤ d := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
      have hR : X ≤ c * d := hX.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
      have hW : X ≤ c ^ 2 * d ^ 2 := hX.trans
        (mul_le_mul (min_le_right _ _) (by nlinarith only [hd]) (by linarith) (sq_nonneg _))
      exact ⟨(mul_le_mul_of_nonneg_right hR (by linarith only [hLQ])).trans hlo,
        (mul_le_mul_of_nonneg_right hW (sq_nonneg _)).trans hh.1⟩
    have hP := hpair (Real.log n ^ A) (by simpa only [one_mul] using h₁ k hk₁ j hj)
    have hE := hpair (Cp * Real.log n ^ Bp) (h₂ k hk₂ j hj)
    exact ⟨hQpos, by dsimp only [scaleW]; nlinarith only [hQr], hWupper, hh.2.1,
      hP.1, hP.2, hE.1, hE.2⟩

end FPPCurvature
