/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermitePhysicalMatrix
public import LeanPool.HalflineCapacityBounds.C112MetaplecticGaussian
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Algebra.Polynomial

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Polynomial
open scoped Topology

namespace C112.Hermite

/-- The nth parameter derivative of the generating function. -/
def generatingTerm (n : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  ((oscillatorPolynomial 1 n).map Complex.ofRealHom).eval ((x : ℂ) - z) * coherent z x

private lemma coherent_deriv (z : ℂ) (x : ℝ) :
    HasDerivAt (fun w => coherent w x) (2 * ((x : ℂ) - z) * coherent z x) z := by
  have h := (((hasDerivAt_id z).const_mul (2 * (x : ℂ))).const_add (-(x : ℂ) ^ 2 / 2)).sub
    ((hasDerivAt_id z).pow 2)
  have hexp : HasDerivAt (fun w : ℂ => -(x : ℂ) ^ 2 / 2 + 2 * (x : ℂ) * w - w ^ 2)
      (2 * ((x : ℂ) - z)) z := by
    convert h using 1
    · rfl
    · simp only [id_eq]
      norm_num
      ring
  simpa only [coherent, mul_comm] using hexp.cexp

theorem generatingTerm_deriv (n : ℕ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun w => generatingTerm n w x) (generatingTerm (n + 1) z x) z := by
  let P := (oscillatorPolynomial 1 n).map Complex.ofRealHom
  have hd : HasDerivAt (fun w : ℂ => (x : ℂ) - w) (-1) z := by
    convert (hasDerivAt_const z (x : ℂ)).sub (hasDerivAt_id z) using 1
    · rfl
    · ring
  have h := ((P.hasDerivAt ((x : ℂ) - z)).comp z hd).mul (coherent_deriv z x)
  convert h using 1
  · rfl
  · unfold generatingTerm
    rw [oscillatorPolynomial_succ]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      ← Polynomial.derivative_map, eval_sub, eval_mul, eval_C, eval_X, Function.comp_apply]
    change (Complex.ofRealHom (2 * 1) * ((x : ℂ) - z) * P.eval ((x : ℂ) - z) -
      P.derivative.eval ((x : ℂ) - z)) * coherent z x = _
    norm_num
    ring

theorem generatingTerm_zero (n : ℕ) (x : ℝ) : generatingTerm n 0 x = (raw n x : ℂ) := by
  have h : ((oscillatorPolynomial 1 n).map Complex.ofRealHom).eval (x : ℂ) =
      (((oscillatorPolynomial 1 n).eval x : ℝ) : ℂ) :=
    Polynomial.eval_map_apply Complex.ofRealHom x
  unfold generatingTerm raw polynomialGaussian coherent
  rw [sub_zero, h]
  push_cast
  simp

private lemma norm_coherent_le (R : ℝ) {z : ℂ} (hz : ‖z‖ ≤ R) (x : ℝ) :
    ‖coherent z x‖ ≤ Real.exp (-x ^ 2 / 4 + 5 * R ^ 2) := by
  rw [coherent, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have e : (-(x : ℂ) ^ 2 / 2 + 2 * (x : ℂ) * z - z ^ 2).re =
      -x ^ 2 / 2 + 2 * x * z.re + (-z ^ 2).re := by
    have ha : -(x : ℂ) ^ 2 / 2 = ((-x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    have hb : 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) := by push_cast; ring
    rw [sub_eq_add_neg, Complex.add_re, Complex.add_re, ha, hb]
    have hpow : ((x : ℂ) ^ 2).re = x ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp [Complex.mul_re, hpow]
  rw [e]
  have hzre : |z.re| ≤ R := (Complex.abs_re_le_norm _).trans hz
  have hzz : (-z ^ 2).re ≤ R ^ 2 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_neg, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have hprod : x * z.re ≤ |x| * R := calc
    _ ≤ |x * z.re| := le_abs_self _
    _ = |x| * |z.re| := abs_mul _ _
    _ ≤ |x| * R := mul_le_mul_of_nonneg_left hzre (abs_nonneg _)
  nlinarith only [hprod, hzz, sq_nonneg (|x| - 4 * R), sq_abs x]

private lemma polynomial_envelope (P : Polynomial ℂ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ b : ℝ → ℝ, Integrable b volume ∧
      ∀ x : ℝ, ∀ z : ℂ, ‖z‖ ≤ R →
        ‖P.eval ((x : ℂ) - z) * coherent z x‖ ≤ b x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨b, hb, hPb⟩ := hP
    obtain ⟨d, hd, hQd⟩ := hQ
    refine ⟨fun x => b x + d x, hb.add hd, ?_⟩
    intro x z hz
    rw [eval_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hPb x z hz) (hQd x z hz))
  | monomial n c =>
    let b : ℝ → ℝ := fun x => (‖c‖ * Real.exp (5 * R ^ 2)) * (x ^ 2 + 1 + R) ^ n * Real.exp (-x
      ^ 2 / 4)
    refine ⟨b, ?_, ?_⟩
    · have h := integrable_polynomial_mul_gaussian (show (0 : ℝ) < 1 / 4 by norm_num)
        (C (‖c‖ * Real.exp (5 * R ^ 2)) * (X ^ 2 + 1 + C R) ^ n)
      convert h using 1
      funext x
      simp only [b, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
      rw [show - x ^ 2 / 4 = -(1 / 4) * x ^ 2 by ring]
    · intro x z hz
      have hx : ‖(x : ℂ) - z‖ ≤ x ^ 2 + 1 + R := by
        apply (norm_sub_le _ _).trans
        rw [Complex.norm_real, Real.norm_eq_abs]
        nlinarith only [hz, sq_nonneg (|x| - 1 / 2), sq_abs x]
      rw [eval_monomial, norm_mul, norm_mul, norm_pow]
      have hp := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hx n) (norm_nonneg c)
      have he := norm_coherent_le R hz x
      have hm := mul_le_mul hp he (norm_nonneg _) (by positivity)
      rw [Real.exp_add] at hm
      convert hm using 1
      unfold b
      ring

private lemma generatingTerm_bound (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ b : ℝ → ℝ, Integrable b volume ∧
      ∀ x : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → ‖generatingTerm n z x‖ ≤ b x :=
  polynomial_envelope ((oscillatorPolynomial 1 n).map Complex.ofRealHom) R hR

private lemma generatingTerm_continuous (n : ℕ) (z : ℂ) :
    Continuous (generatingTerm n z) := by
  unfold generatingTerm
  exact (((oscillatorPolynomial 1 n).map Complex.ofRealHom).continuous.comp
    (Complex.continuous_ofReal.sub continuous_const)).mul (by unfold coherent; fun_prop)

/-- Differentiation under the chirped Fourier integral, with a polynomial
Gaussian dominator valid on a whole complex parameter neighborhood. -/
theorem integral_generatingTerm_deriv (K : ℝ → ℂ) (hK : AEStronglyMeasurable K volume)
    (hnorm : ∀ x, ‖K x‖ = 1) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w => ∫ x, K x * generatingTerm n w x)
      (∫ x, K x * generatingTerm (n + 1) z x) z := by
  let R := ‖z‖ + 1
  obtain ⟨b,hb,hbound⟩ := generatingTerm_bound (n + 1) R (by dsimp [R]; positivity)
  obtain ⟨d,hd,hd_bound⟩ := generatingTerm_bound n R (by dsimp [R]; positivity)
  have hm (w : ℂ) (k : ℕ) : AEStronglyMeasurable (fun x => K x * generatingTerm k w x) volume :=
    hK.mul (generatingTerm_continuous k w).aestronglyMeasurable
  have hi : Integrable (fun x => K x * generatingTerm n z x) volume := by
    apply hd.mono' (hm z n)
    exact Eventually.of_forall fun x => by
      rw [norm_mul, hnorm, one_mul]
      apply hd_bound
      dsimp [R]
      linarith
  have hr (w : ℂ) (hw : w ∈ Metric.ball z 1) : ‖w‖ ≤ R := by
    have h := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at h
    calc
      ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R := by dsimp [R]; linarith
  have hn : ∀ᵐ x : ℝ ∂volume, ∀ w ∈ Metric.ball z 1,
      ‖K x * generatingTerm (n + 1) w x‖ ≤ b x :=
    Eventually.of_forall fun x w hw => by
      rw [norm_mul, hnorm, one_mul]
      exact hbound x w (hr w hw)
  have hderiv : ∀ᵐ x : ℝ ∂volume, ∀ w ∈ Metric.ball z 1,
      HasDerivAt (fun v => K x * generatingTerm n v x)
        (K x * generatingTerm (n + 1) w x) w :=
    Eventually.of_forall fun x w _ => (generatingTerm_deriv n w x).const_mul (K x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ)) (bound := b) (x₀ := z)
    (F := fun v x => K x * generatingTerm n v x)
    (F' := fun v x => K x * generatingTerm (n + 1) v x)
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall (fun w => hm w n)) hi (hm z (n + 1)) hn hb hderiv).2


end C112.Hermite
