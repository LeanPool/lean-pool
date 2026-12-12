/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import LeanPool.Gieseking.LogSineIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smyth’s formula as an iterated circle average

Smyth's identity with the Mahler measure defined as an iterated circle average.
Jensen's formula reduces the inner average of the logarithm to a positive logarithm.
-/

@[expose] public section

open MeasureTheory Set Real
open BibliotecaDoG (Cl2 Cl2_pi G_e_Clausen)
open SerieDoTres (G)

namespace MahlerDoG

/-- A medida de Mahler logarítmica de P(x, y): a média de ln|P| no toro |x| = |y| = 1, primeiro em
x, depois em y.
A definição aceita qualquer função; o nome só se justifica para polinômio. -/
noncomputable def mahler (P : ℂ → ℂ → ℂ) : ℝ :=
  circleAverage (fun y => circleAverage (fun x => Real.log ‖P x y‖) 0 1) 0 1

/-- Em x, a fórmula de Jensen para a reta: a média de ln|1 + x + y| no círculo é log⁺|1 + y|. -/
lemma media_em_x (y : ℂ) : circleAverage (fun x : ℂ => Real.log ‖1 + x + y‖) 0 1 = log⁺ ‖1 + y‖ :=
  by
  have e : (fun x : ℂ => Real.log ‖1 + x + y‖) = fun x => Real.log ‖x - (-(1 + y))‖ := by
    funext x
    congr 2
    ring
  rw [e, circleAverage_log_norm_sub_const_eq_posLog, norm_neg]

/-- A corda de −1 até e^(iθ): |1 + e^(iθ)| = 2·|cos(θ/2)|. -/
lemma corda (θ : ℝ) : ‖1 + circleMap 0 1 θ‖ = 2 * |Real.cos (θ / 2)| := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul]
  have shifted : Complex.exp (Complex.I * ((θ + π : ℝ) : ℂ)) =
      -Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, mul_add, mul_comm Complex.I (θ : ℂ), mul_comm Complex.I (π : ℂ),
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have chord := Complex.norm_exp_I_mul_ofReal_sub_one (θ + π)
  rw [shifted, show -Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      -(1 + Complex.exp ((θ : ℂ) * Complex.I)) by ring, norm_neg,
    Real.norm_eq_abs, abs_mul, abs_two,
    show (θ + π) / 2 = θ / 2 + π / 2 by ring, Real.sin_add_pi_div_two] at chord
  exact chord

/-- A fatia no ângulo θ de y = e^(iθ). -/
noncomputable def fatiaCos (θ : ℝ) : ℝ := log⁺ (2 * |Real.cos (θ / 2)|)

/-- A mesma fatia, contada a partir de −1: log⁺(2·|sen(φ/2)|). -/
noncomputable def fatiaSen (φ : ℝ) : ℝ := log⁺ (2 * |Real.sin (φ / 2)|)

lemma fatiaCos_continua : Continuous fatiaCos := by
  unfold fatiaCos
  fun_prop

lemma fatiaSen_continua : Continuous fatiaSen := by
  unfold fatiaSen
  fun_prop

/-- ∫₀^(2π) fatiaCos = 2·∫₀^π fatiaSen: a volta se dobra em duas meias-voltas a partir de −1. -/
lemma dobra : ∫ θ in (0 : ℝ)..2 * π, fatiaCos θ = 2 * ∫ φ in (0 : ℝ)..π, fatiaSen φ := by
  have hpi := Real.pi_pos
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
    (fatiaCos_continua.intervalIntegrable _ _) (fatiaCos_continua.intervalIntegrable _ _)]
  have h1 : ∫ θ in (0 : ℝ)..π, fatiaCos θ = ∫ φ in (0 : ℝ)..π, fatiaSen φ := by
    have := intervalIntegral.integral_comp_sub_left fatiaCos π (a := 0) (b := π)
    simp only [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    unfold fatiaCos fatiaSen
    rw [show (π - φ) / 2 = π / 2 - φ / 2 by ring, Real.cos_pi_div_two_sub]
  have h2 : ∫ θ in π..2 * π, fatiaCos θ = ∫ φ in (0 : ℝ)..π, fatiaSen φ := by
    have := intervalIntegral.integral_comp_add_right fatiaCos π (a := 0) (b := π)
    simp only [zero_add] at this
    rw [show (2 : ℝ) * π = π + π by ring, ← this]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    unfold fatiaCos fatiaSen
    rw [show (φ + π) / 2 = φ / 2 + π / 2 by ring, Real.cos_add_pi_div_two, abs_neg]
  rw [h1, h2]
  ring

/-- De 0 a π: o log⁺ começa onde a corda vale o raio, em π/3, e daí a área é G. -/
lemma meia_volta : ∫ φ in (0 : ℝ)..π, fatiaSen φ = G := by
  have hpi := Real.pi_pos
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 3)
    (fatiaSen_continua.intervalIntegrable _ _) (fatiaSen_continua.intervalIntegrable _ _)]
  have hzero : ∫ φ in (0 : ℝ)..π / 3, fatiaSen φ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun φ hφ => ?_]
    · simp
    rw [uIcc_of_le (by positivity)] at hφ
    obtain ⟨h0, h1⟩ := hφ
    change fatiaSen φ = 0
    unfold fatiaSen
    rw [posLog_eq_zero_iff]
    have hs0 : 0 ≤ Real.sin (φ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by
      linarith)
    have hs1 : Real.sin (φ / 2) ≤ Real.sin (π / 6) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_six] at hs1
    rw [abs_of_nonneg hs0, abs_of_nonneg (by linarith)]
    linarith
  have hlog : ∫ φ in π / 3..π, fatiaSen φ = ∫ φ in π / 3..π, Real.log (2 * Real.sin (φ / 2)) := by
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le (by linarith)] at hφ
    obtain ⟨h0, h1⟩ := hφ
    unfold fatiaSen
    have hs1 : Real.sin (π / 6) ≤ Real.sin (φ / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_six] at hs1
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.sin (φ / 2)), posLog_eq_log]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hneg : ∀ θ, 0 ≤ θ → θ ≤ 2 * π → ∫ t in (0 : ℝ)..θ, Real.log (2 * Real.sin (t / 2)) = -Cl2 θ
    := by
    intro θ h0 h1
    rw [IntegralDaCorda.Clausen_integral θ h0 h1, intervalIntegral.integral_neg, neg_neg]
  rw [hzero, zero_add, hlog,
    ← intervalIntegral.integral_interval_sub_left (IntegralDaCorda.integravel 0 π)
      (IntegralDaCorda.integravel 0 (π / 3)),
    hneg π hpi.le (by linarith), hneg (π / 3) (by positivity) (by linarith), Cl2_pi, G_e_Clausen]
  ring

/-- **A fórmula de Smyth: m(1 + x + y) = G/π**, como média iterada no toro (por Fubini, igual à
média no toro; essa
igualdade está em `MahlerNoToro.lean`, A142). -/
theorem smyth : mahler (fun x y => 1 + x + y) = G / π := by
  have hpi := Real.pi_pos
  unfold mahler
  simp only [media_em_x]
  rw [circleAverage_def, smul_eq_mul]
  rw [intervalIntegral.integral_congr (g := fatiaCos) fun θ _ => by
    rw [corda]
    rfl]
  rw [dobra, meia_volta]
  field_simp

end MahlerDoG
