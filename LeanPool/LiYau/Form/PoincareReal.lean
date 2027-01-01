/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.UniformII

/-! # Local L² mass from Poincaré and the local L¹ norm -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}

theorem HasPoincare.real (P : h.HasPoincare d R C) (hC : 0 ≤ C)
    (hr : 0 < r) (j : r ≤ R) (o : X) (a : F) (k : μ (ball o r) < ⊤) :
    (∫ x in ball o r, (D.j a x - ⨍ y in ball o r, D.j a y ∂μ)^2 ∂μ) ≤
      C*r^2 * ∫ x in ball o r, h.formGamma d a x ∂μ := by
  let : IsFiniteMeasure (μ.restrict (ball o r)) := isFiniteMeasure_restrict.mpr k.ne
  let f := ⇑(D.j a)
  let A := ⨍ y in ball o r, f y ∂μ
  have i : IntegrableOn (fun x => (f x - A)^2) (ball o r) μ :=
    ((Lp.memLp (D.j a)).restrict (ball o r) |>.sub (memLp_const A)).integrable_sq
  have v := h.formGamma_integrable d a
  have z := P o r hr j f (.of_global (a:=a) EventuallyEq.rfl)
  have e : (∫⁻ x in ball o r, ENNReal.ofReal (√(h.localGamma d f x)) ^ (2:ℝ) ∂μ) =
      ENNReal.ofReal (∫ x in ball o r, h.formGamma d a x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal v.integrableOn
      (Eventually.of_forall (h.formGamma_nonneg d a))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (h.localGamma_global d (u:=a) (f:=f)
      EventuallyEq.rfl)] with x hx
    rw [ENNReal.rpow_two,← ENNReal.ofReal_pow (sqrt_nonneg _),
      sq_sqrt (h.localGamma_nonneg d f x),hx]
  rw [e,← ENNReal.ofReal_mul (by positivity)] at z
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity : 0 ≤ C*r^2)
    (integral_nonneg (h.formGamma_nonneg d a)))).mp
  rw [ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun _ => sq_nonneg _)]
  refine le_trans (le_of_eq ?_) z
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem HasPoincare.mass (P : h.HasPoincare d R C) (hC : 0 ≤ C)
    (hr : 0 < r) (j : r ≤ R) (o : X) (a : F) (k : μ (ball o r) < ⊤)
    (v : 0 < (μ (ball o r)).toReal) (l : (∫ x in ball o r, |D.j a x| ∂μ) ≤ M) :
    (∫ x in ball o r, (D.j a x)^2 ∂μ) ≤
      2*(C*r^2) * (∫ x in ball o r, h.formGamma d a x ∂μ) +
      2*M/(μ (ball o r)).toReal * ∫ x in ball o r, |D.j a x| ∂μ := by
  let : IsFiniteMeasure (μ.restrict (ball o r)) := isFiniteMeasure_restrict.mpr k.ne
  let f := ⇑(D.j a)
  let A := ⨍ y in ball o r, f y ∂μ
  have i : IntegrableOn (fun x => (f x - A)^2) (ball o r) μ :=
    ((Lp.memLp (D.j a)).restrict (ball o r) |>.sub (memLp_const A)).integrable_sq
  have b := P.real h d hC hr j o a k
  have g : (μ (ball o r)).toReal * |A| ≤ ∫ x in ball o r, |f x| ∂μ := by
    unfold A
    rw [average_eq,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,abs_mul,abs_inv,
      abs_of_pos v,mul_inv_cancel_left₀ v.ne']
    exact abs_integral_le_integral_abs
  calc
    _ ≤ ∫ x in ball o r, 2*(f x - A)^2 + 2*A^2 ∂μ := by
      apply integral_mono (Lp.memLp _ |>.integrable_sq.integrableOn)
        ((i.const_mul _).add (integrable_const _))
      intro x
      change f x ^ 2 ≤ 2*(f x - A)^2 + 2*A^2
      nlinarith [sq_nonneg (f x - 2*A)]
    _ ≤ _ := by
      rw [integral_add (i.const_mul _) (integrable_const _),integral_const_mul,
        setIntegral_const,smul_eq_mul,Measure.real,mul_assoc]
      refine add_le_add (mul_le_mul_of_nonneg_left b zero_le_two) ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ v]
      have g' := mul_le_mul (g.trans l) g (mul_nonneg v.le (abs_nonneg _))
        ((mul_nonneg v.le (abs_nonneg _)).trans (g.trans l))
      unfold f at g'
      nlinarith [sq_abs A,show ((μ (ball o r)).toReal*|A|)^2 =
        (μ (ball o r)).toReal^2*A^2 by rw [mul_pow,sq_abs]]

end
end LiYau.FormData.IsDirichlet
