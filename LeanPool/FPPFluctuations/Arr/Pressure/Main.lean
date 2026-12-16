/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Pressure.Defs
import LeanPool.FPPFluctuations.Arr.Pressure.Chain
import LeanPool.FPPFluctuations.Arr.Pressure.MeanLimit
import LeanPool.FPPFluctuations.Arr.Pressure.Slabs

/-! # The pressure inequality before taking the field limit -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter
open FPPFluctuations.Strip FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.Arr

universe u

/-- Prelimit pressure from the chain moment bound, Jensen, and the time constant. -/
theorem pressure_prelim_of_trialScale (m M : ℝ) : ∃ (b₀ : ℕ) (B₀ c₀ : ℝ), 0 < b₀ ∧ 0 < B₀ ∧
    0 < c₀ ∧ ∀ r h lam : ℝ, 0 < r → 0 < h → 0 < lam → ∃ ε₀ L₀ : ℝ, 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
      1 ≤ ∑' j : ℤ, (∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * cellMinTrunc X L A r h B₀ c₀ j ω))
        ∂X.P) ^ ((b₀ : ℝ)⁻¹) := by
  by_cases hm : 0 < m
  swap
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ _ _ _ _ _ =>
      ⟨1, 1, one_pos, fun _ _ h => (hm h).elim⟩⟩
  let B := 2 * (m + 1) / m
  let c := m / 2
  let R := (max M 0 * (B + 2) + 1) / m + 3
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨b, hbR⟩ := exists_nat_gt (2 * R + 1)
  have hb' : (0 : ℝ) < b := (show 0 ≤ 2 * R + 1 by positivity).trans_lt hbR
  have hb : 0 < b := by exact_mod_cast hb'
  refine ⟨b, B, c, hb, hB, hc, ?_⟩
  intro r h lam hr hh hlam
  refine ⟨(r / h) ^ 2, 1 / r, by positivity, ?_⟩
  intro X hnorm _ hρ L A hL₀ htrial hAL
  have hL : 0 < L := zero_lt_one.trans_le htrial.1
  have hA : 0 < A := (Real.rpow_pos_of_pos hL _).trans_le htrial.2.1
  let a := r * L
  let W := arrW L A
  let θ := lam / b
  have hθ : 0 < θ := div_pos hlam hb'
  have ha : 1 ≤ a := by
    simpa only [a, mul_comm] using (div_le_iff₀ hr).mp hL₀
  have hw : h * W ≤ a := by
    have H := mul_le_mul_of_nonneg_left (pressure_width_le hL (div_nonneg hr.le hh.le) hAL) hh.le
    convert H using 1
    dsimp [a]
    field_simp [hh.ne']
  have hW : 0 < W := Real.sqrt_pos.mpr (mul_pos hL hA)
  have hM : 0 ≤ M := by
    obtain ⟨ω, _⟩ := (Eventually.of_forall (fun _ : X.Ω => True.intro) :
      ∀ᵐ _ω ∂X.P, True).exists
    exact hm.le.trans ((hρ ω 0).1.trans (hρ ω 0).2)
  have hR' : R = (M * (B + 2) + 1) / m + 3 := by dsimp only [R]; rw [max_eq_left hM]
  let g (j : ℤ) := ∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * cellMinTrunc X L A r h B c j ω)) ∂X.P
  refine one_le_pressure_of_axial_lintegrals X hnorm (zero_lt_one.trans_le ha) hA hθ
    (∑' d : ℤ, g d ^ ((b : ℝ)⁻¹)) ?_
  intro k hk
  obtain ⟨color, Y, hY, hind, hae⟩ :=
    exists_pressure_slab_versions X (k := k) (c := c) hm hρ hW.le ha hh hw hB.le hR' hb hbR
  have hθb : (b : ℝ) * θ = lam := by dsimp [θ]; field_simp
  have hg (i : Fin k) (j j' : ℤ) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (b * θ * (0 - Y i j j' ω))) ∂X.P) ≤ g (j' - j) := by
    have he := hae.mono fun ω hω => hω i j j'
    have hmeas := (hY i j j').aemeasurable.congr he
    rw [hθb]
    refine le_of_eq ((lintegral_congr_ae ?_).trans
      (lintegral_pressure_step_eq X rfl ((i : ℝ) * a) j j' lam hmeas))
    filter_upwards [he] with ω hω
    rw [hω, zero_sub, mul_neg, neg_mul]
  let T (ω : X.Ω) := (X.TRV ((k : ℝ) * a) ω + 1 - k * a) / A
  have hT : ∀ᵐ ω ∂X.P, ∃ js : Fin (k + 1) → ℤ, js 0 = 0 ∧
      ∑ i : Fin k, Y i (js i.castSucc) (js i.succ) ω ≤ T ω := by
    filter_upwards [hae] with ω hω
    obtain ⟨js, hj, hs⟩ := exists_pressure_chain X hm hρ hW hA (zero_lt_one.trans_le ha)
      hh hw (le_refl B) k hk ω
    refine ⟨js, hj, ?_⟩
    simp_rw [hω]
    have haxis (t : ℝ) : pt t 0 = t • (e₁ : Pt 1) := by
      simp [pt, Pt.mk, e₁, ← WithLp.toLp_smul]
    have h0 : pt 0 0 = 0 := by rw [haxis, zero_smul]
    simpa only [T, Setting.TRV, h0, haxis] using hs
  have H := lintegral_pressure_chain_colored X.P hb color Y hY hind 0 θ hθ.le g hg T hT
  have hz (ω : X.Ω) :
      0 - T ω = ((((k : ℝ) * a) - 1 - X.TRV ((k : ℝ) * a) ω) / A) := by
    rw [zero_sub]
    dsimp only [T]
    rw [← neg_div]
    congr 1
    ring
  simpa only [mul_zero, hz] using H

end FPPFluctuations.Arr
