/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import LeanPool.Gieseking.Dilogarithm
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clausen and Lobachevsky log-sine integrals

The Clausen function equals a log-sine integral on one period.
A change of variable relates it to the Lobachevsky function, including the value of
the Lobachevsky sum at three angles of π/3.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real Interval
open BibliotecaDoG (Cl2 Cl2_continua Cl2_zero G_e_Clausen Cl2_cento_e_vinte)
open SerieDoTres (G)

namespace IntegralDaCorda

/-- O log da corda, ln(2·sen(t/2)), é integrável em qualquer intervalo (o log de uma função
analítica). -/
lemma integravel (a b : ℝ) : IntervalIntegrable (fun t => Real.log (2 * Real.sin (t / 2))) volume
  a b := by
  have han : AnalyticOnNhd ℝ (fun t : ℝ => 2 * Real.sin (t / 2)) univ := fun x _ => by fun_prop
  exact (han.mono (subset_univ _)).meromorphicOn.intervalIntegrable_log

/-- **A etapa 7**: Cl₂(θ) = −∫₀^θ ln(2·sen(t/2)) dt, para 0 ≤ θ ≤ 2π. -/
theorem Clausen_integral (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    Cl2 θ = ∫ t in (0 : ℝ)..θ, -Real.log (2 * Real.sin (t / 2)) := by
  have hint : IntervalIntegrable (fun t => -Real.log (2 * Real.sin (t / 2))) volume 0 θ :=
    (integravel 0 θ).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 Cl2_continua.continuousOn
    (fun x hx => PicoDoG.margem x hx.1 (by linarith [hx.2])) hint
  rw [Cl2_zero, sub_zero] at h
  exact h.symm

/-- **O G como área**: G = −∫₀^(π/3) ln(2·sen(t/2)) dt, a área debaixo da margem, de 0 a 60°. -/
theorem G_como_area : G = ∫ t in (0 : ℝ)..π / 3, -Real.log (2 * Real.sin (t / 2)) := by
  rw [← G_e_Clausen]
  exact Clausen_integral _ (by positivity) (by linarith [Real.pi_pos])

/-! ## A função de Lobachevsky -/

/-- **A função de Lobachevsky**: Λ(θ) = −∫₀^θ ln|2·sen t| dt. -/
noncomputable def lobachevsky (θ : ℝ) : ℝ := -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin t|

/-- Λ(θ) = ½·Cl₂(2θ), para 0 ≤ θ ≤ π (a troca de variável t = s/2). -/
theorem lobachevsky_e_Clausen (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) : lobachevsky θ = Cl2 (2 * θ) / 2
  := by
  have hC := Clausen_integral (2 * θ) (by linarith) (by linarith)
  rw [intervalIntegral.integral_neg] at hC
  have hsub := intervalIntegral.integral_comp_div (fun t => Real.log (2 * Real.sin t))
    (two_ne_zero' ℝ)
    (a := 0) (b := 2 * θ)
  simp only [zero_div, smul_eq_mul] at hsub
  rw [show 2 * θ / 2 = θ by ring] at hsub
  unfold lobachevsky
  simp only [Real.log_abs]
  linarith

/-- Λ'(θ) = −ln(2·sen θ), para 0 < θ < π. -/
theorem derivada_lobachevsky (θ : ℝ) (h0 : 0 < θ) (h1 : θ < π) :
    HasDerivAt lobachevsky (-Real.log (2 * Real.sin θ)) θ := by
  have hpi := Real.pi_pos
  have hd := ((PicoDoG.margem (2 * θ) (by linarith) (by linarith)).comp θ
    ((hasDerivAt_id' θ).const_mul 2)).div_const 2
  rw [show 2 * θ / 2 = θ by ring] at hd
  have e : -Real.log (2 * Real.sin θ) * (2 * 1) / 2 = -Real.log (2 * Real.sin θ) := by ring
  rw [e] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with s hs
  simp only [Function.comp_apply]
  exact lobachevsky_e_Clausen s hs.1.le hs.2.le

/-- **A soma de Milnor do tetraedro ideal regular**: 3·Λ(π/3) = G. -/
theorem soma_de_Milnor_regular : 3 * lobachevsky (π / 3) = G := by
  have hpi := Real.pi_pos
  rw [lobachevsky_e_Clausen (π / 3) (by positivity) (by linarith), show 2 * (π / 3) = 2 * π / 3 by
    ring,
    Cl2_cento_e_vinte]
  ring

end IntegralDaCorda
