/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import LeanPool.Gieseking.Clausen
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.DiscSeries
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The principal-branch dilogarithm

Tau Ceti’s principal polylogarithm of weight two agrees with the dilogarithm series
on the closed unit disk away from one. The agreement on the unit circle identifies
the derivative of the Clausen function.
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology Metric
open scoped Interval

namespace LiDoisFora

open TauCeti.Polylog

/-- The slit domain of the principal dilogarithm. -/
def D : Set ℂ := {z | 1 - z ∈ slitPlane}

/-- The principal dilogarithm, using Tau Ceti’s polylogarithm of weight two. -/
noncomputable def F : ℂ → ℂ := polylog 2

/-- The radial integral representation of the principal dilogarithm. -/
theorem F_eq_integral (z : ℂ) :
    F z = ∫ t in (0 : ℝ)..1, -Complex.log (1 - z * t) / (t : ℂ) := by
  simpa [F, mul_comm z] using polylog_nat_add_two 0 z

/-- The principal dilogarithm agrees with its power series on the open unit disk. -/
theorem F_e_Li2 (z : ℂ) (hz : ‖z‖ < 1) : F z = BibliotecaDoG.Li2 z := by
  have positiveIndices : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2) (F z) := by
    simpa [F, zpow_two, pow_two] using hasSum_polylog 2 hz
  have allIndices :=
    HasSum.zero_add (f := fun n : ℕ ↦ z ^ n / (n : ℂ) ^ 2) positiveIndices
  simpa [BibliotecaDoG.Li2] using allIndices.tsum_eq.symm

/-- The derivative of the principal dilogarithm on the slit plane. -/
theorem F_derivada (z : ℂ) (hz : z ∈ D) :
    HasDerivAt F (∫ t in (0 : ℝ)..1, 1 / (1 - z * (t : ℂ))) z := by
  simpa [F, mul_comm z, one_div] using hasDerivAt_polylog_nat_add_two 0 hz

/-- Off zero, the derivative of the principal dilogarithm is `-log (1 - z) / z`. -/
theorem F_derivada_log (z : ℂ) (hz : z ∈ D) (hz0 : z ≠ 0) :
    HasDerivAt F (-Complex.log (1 - z) / z) z := by
  simpa only [F, show (2 : ℤ) - 1 = 1 by decide, polylog_one] using
    hasDerivAt_polylog 2 hz hz0

/-- O disco fechado sem o ponto 1 está dentro do domínio. -/
lemma borda_em_D (z : ℂ) (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) : z ∈ D := by
  change 1 - z ∈ slitPlane
  rw [mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have hre : z.re ≠ 1 := fun h => h1 (Complex.ext (by simp [h]) (by simp [him]))
    have hle : z.re ≤ 1 := (re_le_norm z).trans hz
    have hlt := lt_of_le_of_ne hle hre
    simp only [sub_re, one_re]
    linarith
  · right
    simpa using him

/-- **A etapa 4**: no disco fechado, menos no ponto 1, a integral F é o Li₂ (as duas são contínuas
ali e iguais
dentro do disco). -/
theorem F_e_Li2_no_disco_fechado (z : ℂ) (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) : F z = BibliotecaDoG.Li2 z
  := by
  have hEq : EqOn F BibliotecaDoG.Li2 (ball 0 1) := fun w hw => F_e_Li2 w (mem_ball_zero_iff.mp hw)
  have hFc : ContinuousOn F (closedBall 0 1 \ {1}) := fun w hw =>
    (differentiableAt_polylog 2 (borda_em_D w (mem_closedBall_zero_iff.mp hw.1)
      (fun h => hw.2 (mem_singleton_iff.mpr h)))).continuousAt.continuousWithinAt
  have hLc : ContinuousOn BibliotecaDoG.Li2 (closedBall 0 1 \ {1}) :=
    BibliotecaDoG.Li2_continuo.mono sdiff_subset
  have hst : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ {1} := fun w hw =>
    ⟨ball_subset_closedBall hw, fun h => by
      rw [mem_singleton_iff] at h
      rw [h, mem_ball_zero_iff, norm_one] at hw
      exact lt_irrefl _ hw⟩
  have hts : closedBall (0 : ℂ) 1 \ {1} ⊆ closure (ball 0 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact sdiff_subset
  exact hEq.of_subset_closure hFc hLc hst hts ⟨mem_closedBall_zero_iff.mpr hz, fun h => h1
    (mem_singleton_iff.mp h)⟩

/-- Para 0 < θ < 2π, e^(iθ) ≠ 1. -/
lemma exp_ne_um (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) : exp (θ * I) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have him := congrArg Complex.im hn
  simp at him
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hn1 : (n : ℝ) < 1 := by nlinarith
  have a : (0 : ℤ) < n := by exact_mod_cast hn0
  have b : n < 1 := by exact_mod_cast hn1
  omega

/-- No círculo, o dilogaritmo é F: Li₂(e^(iθ)) = F(e^(iθ)), para 0 < θ < 2π. -/
theorem Li2circ_e_F (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    BibliotecaDoG.Li2circ θ = F (exp (θ * I)) := by
  rw [BibliotecaDoG.Li2circ_e_Li2,
    F_e_Li2_no_disco_fechado _ (by rw [norm_exp_ofReal_mul_I]) (exp_ne_um θ h0 h1)]

/-! ## Etapa 5: a derivada ao longo do círculo -/

/-- **A etapa 5**: d/dθ F(e^(iθ)) = −i·log(1 − e^(iθ)), para 0 < θ < 2π. -/
theorem derivada_no_circulo (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    HasDerivAt (fun s : ℝ => F (exp (s * I))) (-I * Complex.log (1 - exp (θ * I))) θ := by
  have hwD : exp ((θ : ℂ) * I) ∈ D := borda_em_D _ (by rw [norm_exp_ofReal_mul_I]) (exp_ne_um θ h0
    h1)
  have hw0 : exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hF := F_derivada_log _ hwD hw0
  have hg : HasDerivAt (fun s : ℝ => exp ((s : ℂ) * I)) (exp ((θ : ℂ) * I) * I) θ := by
    have := (((hasDerivAt_id (θ : ℂ)).mul_const I).cexp).comp_ofReal
    simpa using this
  have h := hF.comp θ hg
  have e : -Complex.log (1 - exp ((θ : ℂ) * I)) / exp ((θ : ℂ) * I) * (exp ((θ : ℂ) * I) * I) =
      -I * Complex.log (1 - exp ((θ : ℂ) * I)) := by
    rw [div_mul_eq_mul_div, mul_comm (exp ((θ : ℂ) * I)) I, ← mul_assoc, mul_div_assoc, div_self
      hw0, mul_one,
      mul_comm, neg_mul, mul_neg]
  rw [e] at h
  exact h

/-! ## Etapa 6: a derivada da Clausen é menos o logaritmo da corda -/

/-- A Clausen é a parte imaginária de F no círculo. -/
lemma Cl2_e_im_F (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    BibliotecaDoG.Cl2 θ = (F (exp (θ * I))).im := by
  rw [← Li2circ_e_F θ h0 h1, BibliotecaDoG.Li2circ_partes]
  simp

/-- **A etapa 6**: Cl₂'(θ) = −ln|1 − e^(iθ)|, menos o logaritmo da corda de 1 a e^(iθ), para 0 < θ
< 2π. -/
theorem derivada_Clausen (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    HasDerivAt BibliotecaDoG.Cl2 (-Real.log ‖1 - exp (θ * I)‖) θ := by
  have hd := derivada_no_circulo θ h0 h1
  have him := imCLM.hasFDerivAt.comp_hasDerivAt θ hd
  have hval : imCLM (-I * Complex.log (1 - exp ((θ : ℂ) * I))) = -Real.log ‖1 - exp ((θ : ℂ) * I)‖
    := by
    simp [Complex.log_re]
  rw [hval] at him
  refine him.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with s hs
  simp only [Function.comp_apply, imCLM_apply]
  exact Cl2_e_im_F s hs.1 hs.2

/-! ## Etapa 8a: em 60°, a corda vale o raio e a margem zera -/

/-- Em 60°, a corda de 1 a e^(iπ/3) vale 1, o raio: o triângulo equilátero. -/
lemma corda_sessenta : ‖1 - exp (((Real.pi / 3 : ℝ) : ℂ) * I)‖ = 1 := by
  have e : (1 : ℂ) - exp (((Real.pi / 3 : ℝ) : ℂ) * I) = exp (((-(Real.pi / 3) : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · rw [sub_re, one_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_neg,
      Real.cos_pi_div_three]
      norm_num
    · rw [sub_im, one_im, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg]
      ring
  rw [e, norm_exp_ofReal_mul_I]

/-- **A margem zera em 60°**: Cl₂'(π/3) = 0, onde a corda vale o raio (a condição de primeira ordem
do pico do G). -/
theorem margem_zera_em_sessenta : HasDerivAt BibliotecaDoG.Cl2 0 (Real.pi / 3) := by
  have h := derivada_Clausen (Real.pi / 3) (by positivity) (by linarith [Real.pi_pos])
  rw [corda_sessenta, Real.log_one, neg_zero] at h
  exact h

end LiDoisFora

namespace SerieRapida

/-- A corda de 1 a e^(ix) vale 2·sen(x/2), para 0 ≤ x ≤ 2π. -/
lemma corda (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 2 * Real.pi) :
    ‖1 - exp ((x : ℂ) * I)‖ = 2 * Real.sin (x / 2) := by
  have hs : 0 ≤ Real.sin (x / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [norm_sub_rev, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg zero_le_two hs)]

end SerieRapida

namespace PicoDoG

open scoped Real
open BibliotecaDoG (Cl2)

/-- A margem: Cl₂'(x) = −ln(2·sen(x/2)), para 0 < x < 2π. -/
theorem margem (x : ℝ) (h0 : 0 < x) (h1 : x < 2 * π) :
    HasDerivAt Cl2 (-Real.log (2 * Real.sin (x / 2))) x := by
  have h := LiDoisFora.derivada_Clausen x h0 h1
  rw [SerieRapida.corda x h0.le h1.le] at h
  exact h

end PicoDoG
