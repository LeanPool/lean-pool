/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import LeanPool.Gieseking.MahlerMeasure
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smyth’s formula on the torus

Smyth's identity with the Mahler measure defined as a normalized integral over the torus.
The logarithmic integrand has an integrable absolute value, so Fubini relates the torus
integral to the iterated circle-average formula.
-/

@[expose] public section

open MeasureTheory Set Real
open SerieDoTres (G)
open MahlerDoG (mahler smyth)

namespace MahlerNoToro

/-- **A medida de Mahler no toro**: a média de ln|P| em |x| = |y| = 1, como integral dupla em [0,
2π]². A definição
aceita qualquer função, e no Mathlib a integral de uma função não integrável vale 0 por convenção;
o nome só se
justifica quando ln|P| é integrável no toro, o que para 1 + x + y está provado (`F_integravel`). -/
noncomputable def mahlerToro (P : ℂ → ℂ → ℂ) : ℝ :=
  ((2 * π) ^ 2)⁻¹ * ∫ q in Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π), Real.log ‖P (circleMap 0 1 q.1)
    (circleMap 0 1 q.2)‖

/-- O integrando de 1 + x + y. -/
noncomputable def F (q : ℝ × ℝ) : ℝ := Real.log ‖1 + circleMap 0 1 q.1 + circleMap 0 1 q.2‖

lemma mF : Measurable F := by
  unfold F
  exact Real.measurable_log.comp (((continuous_const.add ((continuous_circleMap 0 1).comp
    continuous_fst)).add
    ((continuous_circleMap 0 1).comp continuous_snd)).norm.measurable)

/-- Para y = e^(iφ) fixo, a fatia em x é ln|x − a|, com a = −(1 + y). -/
lemma F_fatia (φ θ : ℝ) : F (θ, φ) = Real.log ‖circleMap 0 1 θ - (-(1 + circleMap 0 1 φ))‖ := by
  unfold F
  congr 2
  ring

lemma fatia_integravel (φ : ℝ) : IntegrableOn (fun θ => F (θ, φ)) (Ioc 0 (2 * π)) := by
  have h : CircleIntegrable (fun z => Real.log ‖z - (-(1 + circleMap 0 1 φ))‖) 0 1 :=
    circleIntegrable_log_norm_sub_const 1
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  simp only [F_fatia]
  exact h

lemma norma_a (φ : ℝ) : ‖-(1 + circleMap 0 1 φ)‖ ≤ 2 := by
  rw [norm_neg]
  calc ‖1 + circleMap 0 1 φ‖ ≤ ‖(1 : ℂ)‖ + ‖circleMap 0 1 φ‖ := norm_add_le _ _
    _ = 2 := by rw [norm_circleMap_zero, norm_one, abs_one]; norm_num

/-- **A cota da fatia**: ∫ |ln|x − a|| no círculo não passa de 2·2π·log⁺ 3. -/
lemma cota_fatia (φ : ℝ) : ∫ θ in Ioc 0 (2 * π), ‖F (θ, φ)‖ ≤ 2 * (2 * π * log⁺ 3) := by
  have hpi := Real.pi_pos
  have ha := norma_a φ
  set a := -(1 + circleMap 0 1 φ) with hadef
  have hlog : IntegrableOn (fun θ => Real.log ‖circleMap 0 1 θ - a‖) (Ioc 0 (2 * π)) := by
    have := fatia_integravel φ
    simpa only [F_fatia] using this
  have hcont : Continuous fun θ => log⁺ ‖circleMap 0 1 θ - a‖ :=
    Real.continuous_posLog.comp ((continuous_circleMap 0 1).sub continuous_const).norm
  have hpos : IntegrableOn (fun θ => log⁺ ‖circleMap 0 1 θ - a‖) (Ioc 0 (2 * π)) :=
    hcont.integrableOn_Ioc
  -- |ln t| = 2·log⁺ t − ln t
  have e : ∀ θ, ‖F (θ, φ)‖ = 2 * log⁺ ‖circleMap 0 1 θ - a‖ - Real.log ‖circleMap 0 1 θ - a‖ := by
    intro θ
    rw [F_fatia, ← hadef, Real.norm_eq_abs, Real.abs_log_eq_posLog_add_posLog_inv,
      ← Real.posLog_sub_posLog_inv (x := ‖circleMap 0 1 θ - a‖)]
    ring
  simp only [e]
  rw [integral_sub (hpos.const_mul 2) hlog, integral_const_mul]
  -- a fórmula de Jensen: ∫ ln|x − a| = 2π·log⁺|a|
  have hJ : ∫ θ in Ioc 0 (2 * π), Real.log ‖circleMap 0 1 θ - a‖ = 2 * π * log⁺ ‖a‖ := by
    have h := circleAverage_log_norm_sub_const_eq_posLog (a := a)
    rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)] at h
    field_simp at h
    linarith
  -- e log⁺|x − a| ≤ log⁺ 3
  have hm : ∫ θ in Ioc 0 (2 * π), log⁺ ‖circleMap 0 1 θ - a‖ ≤ ∫ θ in Ioc 0 (2 * π), log⁺ (3 : ℝ)
    := by
    refine setIntegral_mono_on hpos (continuous_const : Continuous fun _ : ℝ => log⁺ (3 :
      ℝ)).integrableOn_Ioc measurableSet_Ioc
      fun θ _ => Real.posLog_le_posLog (by linarith [norm_nonneg (circleMap 0 1 θ - a)]) ?_
    calc ‖circleMap 0 1 θ - a‖ ≤ ‖circleMap 0 1 θ‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [norm_circleMap_zero, abs_one]; linarith
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul, sub_zero] at hm
  rw [hJ]
  have : 0 ≤ log⁺ ‖a‖ := Real.posLog_nonneg
  nlinarith

/-- **ln|1 + x + y| é integrável no toro.** -/
lemma F_integravel : IntegrableOn F (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π)) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integrable_prod_iff' mF.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun φ => fatia_integravel φ
  · refine Integrable.mono' (integrable_const (2 * (2 * π * log⁺ 3)))
      (mF.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact cota_fatia φ

/-- **A média no toro é a média iterada** (Fubini), para 1 + x + y. -/
theorem toro_e_iterada : mahlerToro (fun x y => 1 + x + y) = mahler (fun x y => 1 + x + y) := by
  have hpi := Real.pi_pos
  have hF := F_integravel
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF
  unfold mahlerToro mahler
  simp only [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity : (0 :
    ℝ) ≤ 2 * π)]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint := integral_prod_symm F hF
  simp only [F] at hint
  rw [hint]
  simp only [integral_const_mul]
  ring

/-- **A fórmula de Smyth no toro: m(1 + x + y) = G/π**, com a medida de Mahler na definição usual.
-/
theorem smyth_no_toro : mahlerToro (fun x y => 1 + x + y) = G / π := by
  rw [toro_e_iterada, smyth]

end MahlerNoToro
