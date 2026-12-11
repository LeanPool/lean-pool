/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPackingExpTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Eq14 Actual Packing Loss Budget -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace C181Broader

private theorem eq14_actual_exp_half_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-c * R) ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop (-Real.log (1 / 2) / c)] with R hR
  have hr := (div_le_iff₀ hc).mp hR
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
  apply Real.exp_le_exp.mpr
  linarith only [hr, mul_comm c R]

/-- Genuine uniform real-radius budgets for the *two physical collars*.
The inner sinc mass stays at least 1/2; coherent loss after summing m
windows pays m times the certified full-copy exterior factor. The final
squared defect is at most exp(-cR) with no rank or profile premise. -/
theorem eq14_actual_packing_loss_budget {d : ℕ} {b h qi qm qo : ℝ}
    (hb : 0 < b) (hh : 0 < h) (him : qi < qm) (hmo : qm < qo) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      let H := R * h
      let δ := Real.exp (-c * R)
      let ε := δ / (16 * ((m : ℝ) + 1))
      1 ≤ R ∧ δ ≤ 1 / 2 ∧ 0 ≤ ε ∧
      ENNReal.ofReal (1 / 2) ≤ ∫⁻ y in Metric.closedBall (0 : PhysicalSpace d) ((qm-qi) * H / 4),
        ENNReal.ofReal (eq14RealRadiusSincTensor b R y) ∧
      (2 : ℝ≥0∞)^d * (∫⁻ y in (Metric.closedBall (0 : PhysicalSpace d) ((qo-qm) * H / 4))ᶜ,
        ENNReal.ofReal (eq14RealRadiusSincTensor b R y)) ≤ ENNReal.ofReal ε ∧
      0 < 1 / 2 - Real.sqrt ((m : ℝ) * ε) ∧
      (m : ℝ) * ε ≤ δ * (1 / 2 - Real.sqrt ((m : ℝ) * ε))^2 := by
  let χi := (qm-qi) * h / 4
  let χo := (qo-qm) * h / 4
  let D := 16 * ((m : ℝ) + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hχi : 0 < χi := div_pos (mul_pos (sub_pos.mpr him) hh) (by norm_num)
  have hχo : 0 < χo := div_pos (mul_pos (sub_pos.mpr hmo) hh) (by norm_num)
  obtain ⟨cI, hcI, hInner⟩ := eq14_actual_sinc_collar_exp_tail (d:=d) hb hχi (C:=1) zero_le_one
  obtain ⟨c, hc, hOuter⟩ := eq14_actual_sinc_collar_exp_tail (d:=d) hb hχo
    (C:=D * (2 : ℝ)^d) (mul_nonneg hD.le (by positivity))
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eq14_actual_exp_half_eventually hc,
    eq14_actual_exp_half_eventually hcI, hInner, hOuter] with R hR hδ hδi hIn hOut
  dsimp only
  let δ := Real.exp (-c * R)
  let ε := δ / D
  let η (y : PhysicalSpace d) := ENNReal.ofReal (eq14RealRadiusSincTensor b R y)
  let B := Metric.closedBall (0 : PhysicalSpace d) (χi * R)
  have hri : (qm-qi) * (R * h) / 4 = χi * R := by dsimp [χi]; ring
  have hro : (qo-qm) * (R * h) / 4 = χo * R := by dsimp [χo]; ring
  rw [hri, hro]
  have hε : 0 ≤ ε := div_nonneg (Real.exp_nonneg _) hD.le
  have hInside : ENNReal.ofReal (1 / 2) ≤ ∫⁻ y in B, η y := by
    have hOutside : (∫⁻ y in Bᶜ, η y) ≤ ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_one, one_mul] at hIn
      exact hIn.trans (ENNReal.ofReal_le_ofReal hδi)
    obtain ⟨hInt, _, h₀, hOne⟩ := eq14_real_radius_sinc_tensor_mass (d:=d) hb hR
    have hMass : (∫⁻ y, η y) = 1 := by
      unfold η
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall
        h₀), hOne, ENNReal.ofReal_one]
    have hAdd : (∫⁻ y in B, η y) + (∫⁻ y in Bᶜ, η y) = 1 :=
      (lintegral_add_compl η Metric.isClosed_closedBall.measurableSet).trans hMass
    have hFinB : (∫⁻ y in B, η y) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((setLIntegral_le_lintegral _ _).trans_eq hMass)
    have hFinC : (∫⁻ y in Bᶜ, η y) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hOutside
    have he := congrArg ENNReal.toReal hAdd
    rw [ENNReal.toReal_add hFinB hFinC, ENNReal.toReal_one] at he
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hOutside
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hl
    apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hFinB).1
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [he, hl]
  have hOutside : (2 : ℝ≥0∞)^d * (∫⁻ y in (Metric.closedBall (0 : PhysicalSpace d) (χo * R))ᶜ,
      η y) ≤ ENNReal.ofReal ε := by
    unfold ε
    rw [ENNReal.ofReal_div_of_pos hD]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hD).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
    rw [ENNReal.ofReal_mul hD.le, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hOut
    exact (by rw [mul_comm _ (ENNReal.ofReal D), ← mul_assoc]; exact hOut)
  have hLoss : (m : ℝ) * ε ≤ δ / 16 := by
    calc
      _ ≤ ((m : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε
      _ = _ := by dsimp [ε, D]; field_simp
  have hSQ : Real.sqrt ((m : ℝ) * ε) ≤ 1 / 4 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg m) hε)]
    norm_num
    linarith only [hLoss, hδ]
  have hk : (1 : ℝ) / 4 ≤ 1 / 2 - Real.sqrt ((m : ℝ) * ε) := by linarith only [hSQ]
  have hCoeff : (1 : ℝ) / 16 ≤ (1 / 2 - Real.sqrt ((m : ℝ) * ε))^2 := by
    have H := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hk 2
    norm_num at H ⊢
    exact H
  exact ⟨hR, hδ, hε, hInside, hOutside, (by norm_num : (0 : ℝ) < 1 / 4).trans_le hk,
    hLoss.trans (by
      rw [div_eq_mul_inv]
      simpa only [one_div] using mul_le_mul_of_nonneg_left hCoeff (Real.exp_nonneg (-c * R)))⟩

end C181Broader
