/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import LeanPool.Gieseking.Dilogarithm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fast series for Gieseking’s constant

A rapidly convergent series for Gieseking's constant.
The proof studies the imaginary part of the dilogarithm on the imaginary axis.
-/

@[expose] public section

open Complex Set Filter Topology
open LiDoisFora (F D F_derivada_log F_e_Li2 F_e_Li2_no_disco_fechado derivada_Clausen)
open BibliotecaDoG (Cl2 Li2 catalanK)
open SerieDoTres (G)

namespace SerieRapida

/-! ## As peças: a corda e o argumento -/

/-- O argumento de 1 − i·tg θ é −θ, para −π/2 < θ < π/2. -/
lemma arg_tangente (θ : ℝ) (h0 : -(Real.pi / 2) < θ) (h1 : θ < Real.pi / 2) :
    arg (1 - I * (Real.tan θ : ℂ)) = -θ := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨h0, h1⟩
  have hc' : Real.cos θ ≠ 0 := hc.ne'
  have e : (1 : ℂ) - I * (Real.tan θ : ℂ) =
      ((1 / Real.cos θ : ℝ) : ℂ) * (cos ((-θ : ℝ) : ℂ) + sin ((-θ : ℝ) : ℂ) * I) := by
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    apply Complex.ext <;>
      simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
        add_re,
        add_im] <;>
      rw [Real.tan_eq_sin_div_cos] <;> field_simp <;> ring
  rw [e, arg_mul_cos_add_sin_mul_I (by positivity)]
  constructor <;> linarith [Real.pi_pos]

/-- O eixo imaginário inteiro está no domínio de F. -/
lemma em_D (t : ℝ) : I * (t : ℂ) ∈ D := by
  change 1 - I * (t : ℂ) ∈ slitPlane
  rw [mem_slitPlane_iff]
  left
  simp

/-! ## 1 e 2: a função h e a sua derivada -/

/-- Im F(i·tg θ): a tangente inversa integral, Ti₂(tg θ). -/
noncomputable def fio (θ : ℝ) : ℝ := (F (I * (Real.tan θ : ℂ))).im

/-- d/dθ Im F(i·tg θ) = θ/(sen θ·cos θ), para 0 < θ < π/2. -/
theorem derivada_fio (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    HasDerivAt fio (θ / (Real.sin θ * Real.cos θ)) θ := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have ht : 0 < Real.tan θ := by rw [Real.tan_eq_sin_div_cos]; positivity
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have htC : (Real.tan θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hcC : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hz0 : I * (Real.tan θ : ℂ) ≠ 0 := mul_ne_zero hI htC
  have hF := F_derivada_log _ (em_D (Real.tan θ)) hz0
  have hg : HasDerivAt (fun s : ℝ => I * (Real.tan s : ℂ)) (I * ((1 / Real.cos θ ^ 2 : ℝ) : ℂ)) θ :=
    ((Real.hasDerivAt_tan hc.ne').ofReal_comp).const_mul I
  have hFg : HasDerivAt (fun s : ℝ => F (I * (Real.tan s : ℂ)))
      (-Complex.log (1 - I * (Real.tan θ : ℂ)) / (I * (Real.tan θ : ℂ)) * (I * ((1 / Real.cos θ ^
        2 : ℝ) : ℂ))) θ :=
    HasDerivAt.comp (h := fun s : ℝ => I * (Real.tan s : ℂ)) θ hF hg
  have h := (imCLM.hasFDerivAt (x := F (I * (Real.tan θ : ℂ)))).comp_hasDerivAt θ hFg
  have e : -Complex.log (1 - I * (Real.tan θ : ℂ)) / (I * (Real.tan θ : ℂ)) *
      (I * ((1 / Real.cos θ ^ 2 : ℝ) : ℂ)) =
      -Complex.log (1 - I * (Real.tan θ : ℂ)) * ((1 / Real.cos θ ^ 2 / Real.tan θ : ℝ) : ℂ) := by
    calc -Complex.log (1 - I * (Real.tan θ : ℂ)) / (I * (Real.tan θ : ℂ)) * (I * ((1 / Real.cos θ
      ^ 2 : ℝ) : ℂ))
        = -Complex.log (1 - I * (Real.tan θ : ℂ)) *
            ((I * ((1 / Real.cos θ ^ 2 : ℝ) : ℂ)) / (I * (Real.tan θ : ℂ))) := by ring
      _ = -Complex.log (1 - I * (Real.tan θ : ℂ)) * (((1 / Real.cos θ ^ 2 : ℝ) : ℂ) / (Real.tan θ
        : ℂ)) := by
            rw [mul_div_mul_left _ _ hI]
      _ = -Complex.log (1 - I * (Real.tan θ : ℂ)) * ((1 / Real.cos θ ^ 2 / Real.tan θ : ℝ) : ℂ) :=
        by
            rw [ofReal_div (1 / Real.cos θ ^ 2) (Real.tan θ)]
  have hval : imCLM (-Complex.log (1 - I * (Real.tan θ : ℂ)) / (I * (Real.tan θ : ℂ)) *
      (I * ((1 / Real.cos θ ^ 2 : ℝ) : ℂ))) = θ / (Real.sin θ * Real.cos θ) := by
    rw [imCLM_apply, e]
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, neg_im, log_im]
    rw [arg_tangente θ (by linarith) h1, Real.tan_eq_sin_div_cos]
    field_simp
  rw [hval] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [fio]

/-- **A função que não se mexe**: h(θ) = Im F(i·tg θ) − θ·ln(tg θ) − [Cl₂(2θ) + Cl₂(π − 2θ)]/2. -/
noncomputable def h (θ : ℝ) : ℝ :=
  fio θ - θ * Real.log (Real.tan θ) - (Cl2 (2 * θ) + Cl2 (Real.pi - 2 * θ)) / 2

/-- h' = 0 em 0 < θ < π/2: os logaritmos das cordas cancelam o log da tangente. -/
theorem derivada_h (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi / 2) : HasDerivAt h 0 θ := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ht : 0 < Real.tan θ := by rw [Real.tan_eq_sin_div_cos]; positivity
  have hA := derivada_fio θ h0 h1
  have hB := (hasDerivAt_id' θ).mul ((Real.hasDerivAt_tan hc.ne').log ht.ne')
  have hC := (derivada_Clausen (2 * θ) (by linarith) (by linarith)).comp θ ((hasDerivAt_id'
    θ).const_mul 2)
  have hD := (derivada_Clausen (Real.pi - 2 * θ) (by linarith) (by linarith)).comp θ
    (((hasDerivAt_id' θ).const_mul 2).const_sub Real.pi)
  rw [corda (2 * θ) (by linarith) (by linarith)] at hC
  rw [corda (Real.pi - 2 * θ) (by linarith) (by linarith)] at hD
  have H := (hA.sub hB).sub ((hC.add hD).div_const 2)
  refine H.congr_deriv ?_
  have e1 : 2 * θ / 2 = θ := by ring
  have e2 : (Real.pi - 2 * θ) / 2 = Real.pi / 2 - θ := by ring
  rw [e1, e2, Real.sin_pi_div_two_sub, Real.tan_eq_sin_div_cos, Real.log_div hs.ne' hc.ne',
    Real.log_mul two_ne_zero hs.ne', Real.log_mul two_ne_zero hc.ne']
  field_simp
  ring

/-! ## 3. h é constante, e vale 0 em 45° -/

/-- h(30°) = h(45°), pelo teorema do valor médio (h' = 0 entre os dois). -/
theorem h_constante : h (Real.pi / 6) = h (Real.pi / 4) := by
  have hpi := Real.pi_pos
  have hd : ∀ x ∈ Icc (Real.pi / 6) (Real.pi / 4), HasDerivAt h 0 x := fun x hx =>
    derivada_h x (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => (0 : ℝ))
    (by linarith : Real.pi / 6 < Real.pi / 4)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hne : Real.pi / 4 - Real.pi / 6 ≠ 0 := by linarith
  have hc' := hc.symm
  rcases div_eq_zero_iff.mp hc' with h' | h'
  · linarith
  · exact absurd h' hne

/-- e^(iπ/2) = i. -/
lemma exp_noventa : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, Real.cos_pi_div_two, I_re]
  · rw [exp_ofReal_mul_I_im, Real.sin_pi_div_two, I_im]

/-- Em 45°: Im F(i) = Im Li₂(i) = K, a Catalan. -/
theorem fio_quarenta_e_cinco : fio (Real.pi / 4) = catalanK := by
  have e1 : I * ((Real.tan (Real.pi / 4) : ℝ) : ℂ) = I := by rw [Real.tan_pi_div_four]; simp
  have hI1 : (I : ℂ) ≠ 1 := fun h => by have := congrArg Complex.im h; simp at this
  unfold fio
  rw [e1, F_e_Li2_no_disco_fechado I (by simp) hI1, ← exp_noventa, ← BibliotecaDoG.Li2circ_e_Li2,
    BibliotecaDoG.quadrado_de_Catalan]
  simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]

/-- h(45°) = K − 0 − (K + K)/2 = 0. -/
theorem h_quarenta_e_cinco : h (Real.pi / 4) = 0 := by
  unfold h
  rw [fio_quarenta_e_cinco, Real.tan_pi_div_four, Real.log_one, mul_zero,
    show Real.pi - 2 * (Real.pi / 4) = Real.pi / 2 by ring, show 2 * (Real.pi / 4) = Real.pi / 2
      by ring]
  unfold catalanK
  ring

/-! ## 4. Em 30° -/

/-- Em 30°: Im F(i/√3) = −(π/12)·ln 3 + (5/6)·G. -/
theorem fio_trinta : fio (Real.pi / 6) = -(Real.pi / 12 * Real.log 3) + 5 / 6 * G := by
  have h0 := h_constante
  rw [h_quarenta_e_cinco] at h0
  unfold h at h0
  rw [show Real.pi - 2 * (Real.pi / 6) = 2 * Real.pi / 3 by ring, show 2 * (Real.pi / 6) = Real.pi
    / 3 by ring,
    BibliotecaDoG.G_e_Clausen, BibliotecaDoG.Cl2_cento_e_vinte, Real.tan_pi_div_six, one_div,
      Real.log_inv,
    Real.log_sqrt (by norm_num)] at h0
  linarith

/-! ## 5. A série: a parte imaginária do Li₂ no eixo imaginário -/

/-- **A tangente inversa integral**: Im Li₂(i·x) = Σ (−1)ᵏ·x^(2k+1)/(2k+1)², para |x| ≤ 1. -/
theorem Ti2 (x : ℝ) (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (Li2 (I *
      x)).im := by
  have hn : ‖I * (x : ℂ)‖ ≤ 1 := by simpa using hx
  have hs := (BibliotecaDoG.Li2_somavel _ hn).hasSum
  have him := ((Complex.hasSum_iff _ _).mp hs).2
  have hpar : ∀ n ∉ Set.range (fun k : ℕ => 2 * k + 1), ((I * (x : ℂ)) ^ n / (n : ℂ) ^ 2).im = 0
    := by
    intro n hn'
    have hev : Even n := by
      rcases Nat.even_or_odd n with he | ⟨k, hk⟩
      · exact he
      · exact absurd ⟨k, hk.symm⟩ hn'
    obtain ⟨m, rfl⟩ := hev
    have e : (I * (x : ℂ)) ^ (m + m) / ((m + m : ℕ) : ℂ) ^ 2 =
        (((-x ^ 2) ^ m / ((m + m : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [← two_mul, pow_mul, mul_pow, I_sq]
      push_cast
      ring
    rw [e, ofReal_im]
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b hab => by simpa using hab
  have h2 := (hinj.hasSum_iff hpar).mpr him
  convert h2 using 1
  · funext k
    simp only [Function.comp_apply]
    have e : (I * (x : ℂ)) ^ (2 * k + 1) = I * ((-1) ^ k * (x : ℂ) ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, mul_pow, I_sq]
      ring
    have e' : I * ((-1) ^ k * (x : ℂ) ^ (2 * k + 1)) / ((2 * k + 1 : ℕ) : ℂ) ^ 2 =
        (((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, e', mul_I_im, ofReal_re]
  · rfl

/-! ## A série rápida -/

/-- A série rápida de G obtida do dilogaritmo no eixo imaginário. -/
theorem serie_rapida :
    G = 2 * √3 / 5 * ∑' k : ℕ, (-1 / 3 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ 2 + Real.pi / 10 *
      Real.log 3 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h13 : (1 : ℝ) < √3 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx : |(1 / √3 : ℝ)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one h3]
    exact h13.le
  have hn : ‖I * ((1 / √3 : ℝ) : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
      positivity),
      div_lt_one h3]
    exact h13
  have hS := Ti2 (1 / √3) hx
  have hv : (Li2 (I * ((1 / √3 : ℝ) : ℂ))).im = fio (Real.pi / 6) := by
    unfold fio
    rw [Real.tan_pi_div_six, F_e_Li2 _ hn]
  have hu : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k * (1 / √3) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
      ((-1 / 3 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ 2) / √3 := by
    intro k
    have hd : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ, pow_mul, hu, show (-1 / 3 : ℝ) = (-1) * (1 / 3) by norm_num, mul_pow]
    field_simp
  have hS2 : HasSum (fun k : ℕ => (-1 / 3 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (√3 * fio (Real.pi
    / 6)) := by
    have := hS.mul_left √3
    rw [hv] at this
    convert this using 1
    funext k
    rw [hterm k]
    field_simp
  rw [hS2.tsum_eq, fio_trinta]
  linear_combination (-(1 / 3) * G + Real.pi / 30 * Real.log 3) * hsq

end SerieRapida
