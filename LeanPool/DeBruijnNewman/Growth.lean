/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.EvenSqrt
public import LeanPool.DeBruijnNewman.DeBruijn

/-!
# Growth of `H_0` and the function `G(w) = H_0(√w)`

`G` is entire of order at most `1/2`.

* `norm_H_zero_le`: `|H_0(z)| ≤ C_Φ exp(((10 + |Im z|)/4) log(10 + |Im z|))`;
* `G` is entire, `G(z²) = H_0(z)`, and `G(0) ≠ 0`;
* `growth_G`: for every `ε > 0`, `|G(w)| ≤ exp(C (1 + |w|)^{1/2+ε})`;
* `G_zero_pos`: under `OnlyRealZeros (H 0)`, every zero of `G` is real and positive.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DBN

/-- `B u − π e^{4u} ≤ (B/4) log B` for `B ≥ 1`. -/
lemma linear_sub_doubleExp_le {B : ℝ} (hB : 1 ≤ B) (u : ℝ) :
    B * u - Real.pi * Real.exp (4 * u) ≤ B / 4 * Real.log B := by
  have hB0 : 0 < B := by linarith
  have hpi := Real.pi_gt_three
  have hc : 0 < B / (4 * Real.pi) := by positivity
  have h1 := Real.add_one_le_exp (4 * u - Real.log (B / (4 * Real.pi)))
  have h2 : Real.exp (4 * u - Real.log (B / (4 * Real.pi))) =
      4 * Real.pi * Real.exp (4 * u) / B := by
    rw [Real.exp_sub, Real.exp_log hc]
    field_simp
  rw [h2] at h1
  have h3 : Real.log (B / (4 * Real.pi)) ≤ Real.log B :=
    Real.log_le_log hc (div_le_self hB0.le (by nlinarith))
  have h4 : B / 4 * (4 * u - Real.log (B / (4 * Real.pi)) + 1) ≤ Real.pi * Real.exp (4 * u) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ B / 4)
    have e : B / 4 * (4 * Real.pi * Real.exp (4 * u) / B) = Real.pi * Real.exp (4 * u) := by
      field_simp
    linarith
  nlinarith

lemma ΦC_pos : 0 < ΦC := by
  unfold ΦC
  have hs := summable_pow_four_exp_neg_pi
  have : 0 < ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n) :=
    hs.tsum_pos (fun n ↦ by positivity) 0 (by positivity)
  have hpi := Real.pi_pos
  positivity

/-- **Growth of `H_0`.** -/
theorem norm_H_zero_le (z : ℂ) :
    ‖H 0 z‖ ≤ ΦC * Real.exp ((10 + |z.im|) / 4 * Real.log (10 + |z.im|)) := by
  set y := |z.im| with hy
  set M := (10 + y) / 4 * Real.log (10 + y) with hM
  have hB : (1 : ℝ) ≤ 10 + y := by have := abs_nonneg z.im; linarith
  have hg : IntegrableOn (fun u : ℝ ↦ ΦC * Real.exp M * Real.exp (-u)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have hbound : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖((Real.exp (0 * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖ ≤
        ΦC * Real.exp M * Real.exp (-u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, one_mul,
      abs_of_pos (Φ_pos hu0.le)]
    have hc : ‖Complex.cos (z * u)‖ ≤ Real.exp (y * u) := by
      calc ‖Complex.cos (z * u)‖ ≤ Real.exp |(z * (u : ℂ)).im| := norm_cos_le_exp _
        _ = Real.exp (y * u) := by rw [im_mul_ofReal, abs_mul, abs_of_pos hu0]
    have hl := linear_sub_doubleExp_le hB u
    calc Φ u * ‖Complex.cos (z * u)‖
        ≤ (ΦC * Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u))) * Real.exp (y * u) :=
          mul_le_mul (Φ_le hu0.le) hc (norm_nonneg _) (by have := ΦC_pos; positivity)
      _ = ΦC * Real.exp ((10 + y) * u - Real.pi * Real.exp (4 * u) + -u) := by
          rw [Real.exp_add, Real.exp_sub, Real.exp_neg]
          rw [show -Real.pi * Real.exp (4 * u) = -(Real.pi * Real.exp (4 * u)) by ring,
            Real.exp_neg]
          have e1 : Real.exp ((10 + y) * u) = Real.exp (9 * u) * Real.exp (y * u) * Real.exp u := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          rw [e1]
          field_simp
      _ ≤ ΦC * Real.exp (M + -u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [hM]; linarith)) ΦC_pos.le
      _ = ΦC * Real.exp M * Real.exp (-u) := by rw [Real.exp_add]; ring
  rw [H]
  calc ‖∫ u in Ioi (0 : ℝ), ((Real.exp (0 * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖
      ≤ ∫ u in Ioi (0 : ℝ), ΦC * Real.exp M * Real.exp (-u) := norm_integral_le_of_norm_le hg hbound
    _ = ΦC * Real.exp M := by
        rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

lemma H_zero_even (z : ℂ) : H 0 (-z) = H 0 z := by
  simp only [H, neg_mul, Complex.cos_neg]

/-- `G(w) = H_0(√w)`. -/
def G : ℂ → ℂ := sqrtComp (H 0)

theorem differentiable_G : Differentiable ℂ G :=
  differentiable_sqrtComp (differentiable_H 0) H_zero_even

theorem G_sq (z : ℂ) : G (z ^ 2) = H 0 z := sqrtComp_sq H_zero_even z

theorem G_zero_ne_zero : G 0 ≠ 0 := by
  have := G_sq 0
  rw [zero_pow two_ne_zero] at this
  rw [this]
  exact H_zero_ne_zero 0

lemma norm_sqrt (w : ℂ) : ‖Complex.sqrt w‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
  rw [Complex.sqrt, show (2⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]

/-- Monotonicity of `x ↦ (10 + x)/4 · log(10 + x)`. -/
lemma growth_fun_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (10 + a) / 4 * Real.log (10 + a) ≤ (10 + b) / 4 * Real.log (10 + b) := by
  have h1 : 0 ≤ Real.log (10 + a) := Real.log_nonneg (by linarith)
  have h2 : Real.log (10 + a) ≤ Real.log (10 + b) := Real.log_le_log (by linarith) (by linarith)
  have h3 : (10 + a) / 4 ≤ (10 + b) / 4 := by linarith
  have h4 : 0 ≤ (10 + a) / 4 := by linarith
  calc (10 + a) / 4 * Real.log (10 + a) ≤ (10 + b) / 4 * Real.log (10 + a) := by gcongr
    _ ≤ (10 + b) / 4 * Real.log (10 + b) := by
        gcongr
        linarith

theorem norm_G_le (w : ℂ) :
    ‖G w‖ ≤ ΦC * Real.exp ((10 + ‖w‖ ^ (1 / 2 : ℝ)) / 4 * Real.log (10 + ‖w‖ ^ (1 / 2 : ℝ))) := by
  have h := norm_H_zero_le (Complex.sqrt w)
  have him : |(Complex.sqrt w).im| ≤ ‖w‖ ^ (1 / 2 : ℝ) := by
    rw [← norm_sqrt]
    exact abs_im_le_norm _
  calc ‖G w‖ = ‖H 0 (Complex.sqrt w)‖ := rfl
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (growth_fun_mono (abs_nonneg _) him)) ΦC_pos.le

/-- **`G` has order at most `1/2`**, in the form `∀ ε > 0, |G(w)| ≤ exp(C (1+|w|)^{1/2+ε})`. -/
theorem growth_G {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ w : ℂ, ‖G w‖ ≤ Real.exp (C * (1 + ‖w‖) ^ (1 / 2 + ε)) := by
  set δ := 2 * ε with hδ
  have hδ0 : 0 < δ := by positivity
  set C := |Real.log ΦC| + (11 : ℝ) ^ (1 + δ) / (4 * δ) + 1 with hC
  refine ⟨C, by positivity, fun w ↦ ?_⟩
  set r := ‖w‖ ^ (1 / 2 : ℝ) with hr
  set X := (1 + ‖w‖) ^ (1 / 2 : ℝ) with hX
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hr0 : 0 ≤ r := by positivity
  have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith) (by norm_num)
  have hrX : r ≤ X := Real.rpow_le_rpow hw0 (by linarith) (by norm_num)
  have h10 : 10 + r ≤ 11 * X := by linarith
  have hY : (1 + ‖w‖) ^ (1 / 2 + ε) = X ^ (1 + δ) := by
    rw [hX, ← Real.rpow_mul (by linarith)]
    congr! 1
    rw [hδ]
    ring
  have hY1 : 1 ≤ X ^ (1 + δ) := Real.one_le_rpow hX1 (by linarith)
  -- `log(10 + r) ≤ (10 + r)^δ/δ`
  have hlog : Real.log (10 + r) ≤ (10 + r) ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ0
  have hmain : (10 + r) / 4 * Real.log (10 + r) ≤ (11 : ℝ) ^ (1 + δ) / (4 * δ) * X ^ (1 + δ) := by
    have hpow : (10 + r) * (10 + r) ^ δ = (10 + r) ^ (1 + δ) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    have hmono : (10 + r) ^ (1 + δ) ≤ (11 * X) ^ (1 + δ) :=
      Real.rpow_le_rpow (by linarith) h10 (by linarith)
    have hsplit : (11 * X) ^ (1 + δ) = (11 : ℝ) ^ (1 + δ) * X ^ (1 + δ) :=
      Real.mul_rpow (by norm_num) (by linarith)
    calc (10 + r) / 4 * Real.log (10 + r) ≤ (10 + r) / 4 * ((10 + r) ^ δ / δ) := by
          gcongr
      _ = (10 + r) ^ (1 + δ) / (4 * δ) := by rw [← hpow]; field_simp
      _ ≤ (11 * X) ^ (1 + δ) / (4 * δ) := by gcongr
      _ = _ := by rw [hsplit]; ring
  have hΦ : ΦC ≤ Real.exp (|Real.log ΦC| * X ^ (1 + δ)) := by
    calc ΦC = Real.exp (Real.log ΦC) := (Real.exp_log ΦC_pos).symm
      _ ≤ Real.exp (|Real.log ΦC| * X ^ (1 + δ)) := by
          gcongr
          calc Real.log ΦC ≤ |Real.log ΦC| := le_abs_self _
            _ = |Real.log ΦC| * 1 := (mul_one _).symm
            _ ≤ |Real.log ΦC| * X ^ (1 + δ) := by gcongr
  calc ‖G w‖ ≤ ΦC * Real.exp ((10 + r) / 4 * Real.log (10 + r)) := norm_G_le w
    _ ≤ Real.exp (|Real.log ΦC| * X ^ (1 + δ)) *
          Real.exp ((11 : ℝ) ^ (1 + δ) / (4 * δ) * X ^ (1 + δ)) :=
        mul_le_mul hΦ (Real.exp_le_exp.mpr hmain) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp ((|Real.log ΦC| + (11 : ℝ) ^ (1 + δ) / (4 * δ)) * X ^ (1 + δ)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (C * (1 + ‖w‖) ^ (1 / 2 + ε)) := by
        rw [hY]
        gcongr
        rw [hC]
        linarith

/-- Under `OnlyRealZeros (H 0)`, every zero of `G` is real and positive. -/
theorem G_zero_pos (h : OnlyRealZeros (H 0)) {w : ℂ} (hw : G w = 0) : 0 < w.re ∧ w.im = 0 := by
  have hs : (Complex.sqrt w).im = 0 := h _ hw
  have hsq := sqrt_sq_eq w
  set a := (Complex.sqrt w).re with ha
  have hsr : Complex.sqrt w = (a : ℂ) := Complex.ext (by simp [ha]) (by simp [hs])
  rw [hsr] at hsq
  have hw' : w = ((a ^ 2 : ℝ) : ℂ) := by rw [← hsq]; push_cast; ring
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at hw'
    have hw0 : w = 0 := by simpa using hw'
    rw [hw0] at hw
    exact G_zero_ne_zero hw
  rw [hw']
  simp only [ofReal_re, ofReal_im, and_true]
  positivity

/-- If `z²` is real and positive, then `z` is real. -/
lemma im_eq_zero_of_sq_pos {z : ℂ} (h : 0 < (z ^ 2).re ∧ (z ^ 2).im = 0) : z.im = 0 := by
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq, Complex.mul_re]
  have him : (z ^ 2).im = 2 * z.re * z.im := by simp [sq, Complex.mul_im]; ring
  rw [him] at h
  rw [hre] at h
  rcases mul_eq_zero.mp h.2 with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · norm_num at h2
    · rw [h2] at h
      nlinarith [sq_nonneg z.im, h.1]
  · exact h1

/-- **Final step of A6, independent of the route taken:** if `G` is a locally uniform limit of
polynomials all of whose zeros are real and positive, then `H_0` is a locally uniform limit of
polynomials with only real zeros (substitute `w = z²`). -/
theorem isRealRootedLimit_H_zero_of_G {Q : ℕ → Polynomial ℂ}
    (hQ : ∀ n w, (Q n).eval w = 0 → 0 < w.re ∧ w.im = 0)
    (hlim : TendstoLocallyUniformly (fun n w ↦ (Q n).eval w) G atTop) :
    IsRealRootedLimit (H 0) := by
  refine ⟨fun n ↦ (Q n).comp (Polynomial.X ^ 2), fun n z hz ↦ ?_, ?_⟩
  · simp only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] at hz
    exact im_eq_zero_of_sq_pos (hQ n _ hz)
  · have h := hlim.comp (fun z : ℂ ↦ z ^ 2) (continuous_pow 2)
    have e1 : (fun n z ↦ ((Q n).comp (Polynomial.X ^ 2)).eval z) =
        fun n ↦ (fun w ↦ (Q n).eval w) ∘ (fun z : ℂ ↦ z ^ 2) := by
      funext n z
      simp [Polynomial.eval_comp]
    have e2 : H 0 = G ∘ (fun z : ℂ ↦ z ^ 2) := by
      funext z
      simp [G_sq]
    rw [e1, e2]
    exact h

end DBN
