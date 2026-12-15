/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean comparison with a small exceptional event

Young's inequality bounds the exceptional contribution using only second
moments. Markov's inequality places the soft minimizer within the connection
window with high probability.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace FPPLattice

theorem reg_soft_measure_sum_gt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {G Z : Ω → ℝ}
    (hG : Integrable (fun ω => (G ω) ^ 2) P)
    (hZ : Integrable (fun ω => (Z ω) ^ 2) P) {C D p : ℝ} (hp : 0 < p)
    (hC : (∫ ω, (G ω) ^ 2 ∂P) ≤ C) (hD : (∫ ω, (Z ω) ^ 2 ∂P) ≤ D) :
    P.real {ω | (C + D + 2) / p < G ω + Z ω} ≤ p := by
  let L := (C + D + 2) / p
  let f (ω : Ω) := G ω ^ 2 + Z ω ^ 2 + 2
  have hf : Integrable f P := (hG.add hZ).add (integrable_const _)
  have hC₀ := (integral_nonneg (fun ω => sq_nonneg (G ω))).trans hC
  have hD₀ := (integral_nonneg (fun ω => sq_nonneg (Z ω))).trans hD
  have hL : 0 < L := by dsimp [L]; positivity
  have hsub : {ω | L < G ω + Z ω} ⊆ {ω | L ≤ f ω} := by
    intro ω hω
    change L < G ω + Z ω at hω
    change L ≤ G ω ^ 2 + Z ω ^ 2 + 2
    nlinarith only [hω, sq_nonneg (G ω - 1), sq_nonneg (Z ω - 1),
      sq_nonneg (G ω), sq_nonneg (Z ω)]
  refine (measureReal_mono hsub).trans ?_
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P (fun ω => show 0 ≤ f ω by dsimp [f]; positivity)) hf L
  dsimp only [f] at h
  have hsplit : (∫ ω, G ω ^ 2 + Z ω ^ 2 + 2 ∂P) =
      (∫ ω, G ω ^ 2 ∂P) + (∫ ω, Z ω ^ 2 ∂P) + 2 := by
    have hsum : Integrable (fun ω => G ω ^ 2 + Z ω ^ 2) P := hG.add hZ
    rw [integral_add hsum (integrable_const _), integral_add hG hZ]
    simp
  rw [hsplit] at h
  have hLp : L * p = C + D + 2 := div_mul_cancel₀ _ hp.ne'
  exact (le_of_mul_le_mul_left ((h.trans (by linarith only [hC, hD])).trans_eq hLp.symm) hL)

theorem reg_soft_integral_comparison {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X G : Ω → ℝ} (hX : Integrable X P) (hG : Integrable G P)
    (hX₂ : Integrable (fun ω => X ω ^ 2) P) (hG₂ : Integrable (fun ω => G ω ^ 2) P)
    {B : Set Ω} (hB : MeasurableSet B) {η e : ℝ} (hη : 0 < η) (he : 0 ≤ e)
    (hgood : ∀ᵐ ω ∂P, ω ∉ B → X ω ≤ G ω + e) :
    (∫ ω, X ω ∂P) ≤ (∫ ω, G ω ∂P) + e +
      η * ((∫ ω, X ω ^ 2 ∂P) + (∫ ω, G ω ^ 2 ∂P)) + η⁻¹ * P.real B := by
  classical
  let U (ω : Ω) := η * (X ω ^ 2 + G ω ^ 2)
  let V := B.indicator (fun _ => η⁻¹)
  have hU : Integrable U P := (hX₂.add hG₂).const_mul η
  have hV : Integrable V P := (integrable_const _).indicator hB
  have hbound : ∀ᵐ ω ∂P, X ω ≤ G ω + e + U ω + V ω := by
    filter_upwards [hgood] with ω hω
    by_cases hw : ω ∈ B
    · rw [show V ω = η⁻¹ from indicator_of_mem hw _]
      have hY (x : ℝ) : x ≤ η * x ^ 2 + η⁻¹ / 2 := by
        apply (mul_le_mul_iff_right₀ hη).mp
        have hprod : η⁻¹ * η = 1 := inv_mul_cancel₀ hη.ne'
        nlinarith only [sq_nonneg (η * x - 1 / 2), hprod]
      dsimp [U]
      nlinarith only [hY (X ω), hY (-G ω), he]
    · rw [show V ω = 0 from indicator_of_notMem hw _]
      have hn : 0 ≤ U ω := by dsimp [U]; positivity
      linarith only [hω hw, hn]
  have hGe : Integrable (fun ω => G ω + e) P := hG.add (integrable_const _)
  have hGU : Integrable (fun ω => G ω + e + U ω) P := hGe.add hU
  have hi : Integrable (fun ω => G ω + e + U ω + V ω) P := hGU.add hV
  refine (integral_mono_ae hX hi hbound).trans_eq ?_
  rw [integral_add hGU hV, integral_add hGe hU, integral_add hG (integrable_const _)]
  have heqU : (∫ ω, U ω ∂P) = η * ((∫ ω, X ω ^ 2 ∂P) + (∫ ω, G ω ^ 2 ∂P)) := by
    simp only [U, integral_const_mul, integral_add hX₂ hG₂]
  rw [heqU, show (∫ ω, V ω ∂P) = η⁻¹ * P.real B by
    rw [show V = B.indicator (fun _ => η⁻¹) from rfl, integral_indicator_const _ hB]
    exact mul_comm _ _]
  simp

end FPPLattice

end
