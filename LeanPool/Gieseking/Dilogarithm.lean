/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import LeanPool.Gieseking.Clausen
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The principal-branch dilogarithm

An integral defines the dilogarithm on the slit plane.
Its derivative is computed by differentiation under the integral. The integral agrees with
the power series on the open unit disk and on its boundary away from one.
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology Metric
open scoped Interval

namespace LiDoisFora

/-- O domínio: o plano menos o raio [1, ∞). -/
def D : Set ℂ := {z | 1 - z ∈ slitPlane}

lemma slit_aberto : IsOpen slitPlane := by
  have e : slitPlane = {b : ℂ | 0 < b.re} ∪ {y : ℂ | y.im ≠ 0} := Set.ext fun _ => Iff.rfl
  rw [e]
  exact (isOpen_lt continuous_const continuous_re).union (isOpen_ne_fun continuous_im
    continuous_const)

lemma D_aberto : IsOpen D := slit_aberto.preimage (by fun_prop)

/-- O disco aberto está dentro do domínio. -/
lemma disco_em_D (z : ℂ) (hz : ‖z‖ < 1) : z ∈ D := by
  change 1 - z ∈ slitPlane
  rw [mem_slitPlane_iff]
  left
  have := re_le_norm z
  simp only [sub_re, one_re]
  linarith

/-- Para z no domínio e 0 ≤ t ≤ 1, 1 − z·t não cai no corte do logaritmo. -/
lemma corte (z : ℂ) (hz : z ∈ D) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 - z * t ∈ slitPlane := by
  have hre : (1 - z * (t : ℂ)).re = 1 - z.re * t := by simp
  have him : (1 - z * (t : ℂ)).im = -(z.im * t) := by simp
  have hz' : 0 < 1 - z.re ∨ z.im ≠ 0 := by
    have h := hz
    simp only [D, mem_ofPred_eq, mem_slitPlane_iff] at h
    simpa using h
  rw [mem_slitPlane_iff, hre, him]
  rcases hz' with h | h
  · left
    rcases h1.lt_or_eq with h1' | h1'
    · nlinarith [mul_nonneg h0 h.le]
    · subst h1'
      linarith
  · by_cases ht : t = 0
    · left
      simp [ht]
    · right
      exact neg_ne_zero.mpr (mul_ne_zero h ht)

/-- O integrando, −log(1 − z·t)/t. -/
noncomputable def f (z : ℂ) (t : ℝ) : ℂ := -Complex.log (1 - z * t) / t

/-- A derivada do integrando em z: 1/(1 − z·t). -/
lemma derivada_integrando (z : ℂ) (t : ℝ) (hs : 1 - z * t ∈ slitPlane) (ht : t ≠ 0) :
    HasDerivAt (fun w => f w t) (1 / (1 - z * t)) z := by
  have h1 : HasDerivAt (fun w : ℂ => 1 - w * (t : ℂ)) (-(t : ℂ)) z := by
    simpa using ((hasDerivAt_id z).mul_const (t : ℂ)).const_sub 1
  have h2 := ((hasDerivAt_log hs).comp z h1).neg.div_const (t : ℂ)
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  have e : -((1 - z * (t : ℂ))⁻¹ * -(t : ℂ)) / (t : ℂ) = 1 / (1 - z * t) := by
    rw [mul_neg, neg_neg, mul_div_assoc, div_self ht', mul_one, one_div]
  rw [e] at h2
  exact h2

/-- A derivada em t de −log(1 − z·t): z/(1 − z·t). -/
lemma derivada_g (z : ℂ) (s : ℝ) (hs : 1 - z * s ∈ slitPlane) :
    HasDerivAt (fun r : ℝ => -Complex.log (1 - z * r)) (z / (1 - z * s)) s := by
  have h1 : HasDerivAt (fun w : ℂ => 1 - z * w) (-z) (s : ℂ) := by
    simpa using ((hasDerivAt_id (s : ℂ)).const_mul z).const_sub 1
  have h2 := ((hasDerivAt_log hs).comp (s : ℂ) h1).neg.comp_ofReal
  have e : -((1 - z * (s : ℂ))⁻¹ * -z) = z / (1 - z * s) := by
    rw [mul_neg, neg_neg, div_eq_mul_inv, mul_comm]
  rw [e] at h2
  exact h2

/-- **A cota uniforme**: perto de cada ponto do domínio, |1 − z·t| fica longe de zero, para 0 ≤ t ≤
1. -/
lemma cota_uniforme (z₀ : ℂ) (hz₀ : z₀ ∈ D) :
    ∃ ε > 0, closedBall z₀ ε ⊆ D ∧ ∃ δ > 0, ∀ z ∈ closedBall z₀ ε, ∀ t ∈ Icc (0 : ℝ) 1,
      δ ≤ ‖1 - z * (t : ℂ)‖ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp D_aberto z₀ hz₀
  have hsub : closedBall z₀ (ε / 2) ⊆ D := (closedBall_subset_ball (by linarith)).trans hball
  refine ⟨ε / 2, by positivity, hsub, ?_⟩
  have hK : IsCompact (closedBall z₀ (ε / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hne : (closedBall z₀ (ε / 2) ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(z₀, 0), mem_closedBall_self (by positivity), left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne
    (by fun_prop : Continuous fun p : ℂ × ℝ => ‖1 - p.1 * (p.2 : ℂ)‖).continuousOn
  refine ⟨‖1 - p.1 * (p.2 : ℂ)‖, ?_, fun z hz t ht => isMinOn_iff.mp hmin (z, t) ⟨hz, ht⟩⟩
  exact norm_pos_iff.mpr (slitPlane_ne_zero (corte p.1 (hsub hp.1) p.2 hp.2.1 hp.2.2))

/-- **A integrabilidade**: perto de t = 0, o log é pequeno (pelo valor médio), e o integrando é
limitado. -/
lemma integravel (z₀ : ℂ) (hz₀ : z₀ ∈ D) : IntervalIntegrable (f z₀) volume 0 1 := by
  obtain ⟨ε, hε, _, δ, hδ, hcota⟩ := cota_uniforme z₀ hz₀
  have hz₀b : z₀ ∈ closedBall z₀ ε := mem_closedBall_self hε.le
  refine IntervalIntegrable.mono_fun' (g := fun _ => ‖z₀‖ / δ) intervalIntegrable_const ?_ ?_
  · exact (by unfold f; fun_prop : Measurable (f z₀)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r : ℝ => -Complex.log (1 - z₀ * r)) (f' := fun s => z₀ / (1 - z₀ * s)) (C := ‖z₀‖
        / δ)
      (s := Icc (0 : ℝ) 1)
      (fun s hs => (derivada_g z₀ s (corte z₀ hz₀ s hs.1 hs.2)).hasDerivWithinAt)
      (fun s hs => by
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hcota z₀ hz₀b s hs))
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ⟨ht.1.le, ht.2⟩
    simp only [ofReal_zero, mul_zero, sub_zero, Complex.log_one, neg_zero, Real.norm_eq_abs,
      abs_of_pos ht.1] at hmv
    change ‖f z₀ t‖ ≤ ‖z₀‖ / δ
    simp only [f, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    rw [div_le_iff₀ ht.1]
    exact hmv

/-- **O dilogaritmo fora do disco**: F(z) = ∫₀¹ −log(1 − z·t)/t dt, em todo o domínio. -/
noncomputable def F (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, f z t

/-- No disco, F é o Li₂ (a etapa 2). -/
theorem F_e_Li2 (z : ℂ) (hz : ‖z‖ < 1) : F z = BibliotecaDoG.Li2 z := by
  unfold F f
  exact (BibliotecaDoG.Li2_integral z hz).symm

/-- **Derivar sob a integral**: F'(z) = ∫₀¹ dt/(1 − z·t). -/
theorem F_derivada (z₀ : ℂ) (hz₀ : z₀ ∈ D) :
    HasDerivAt F (∫ t in (0 : ℝ)..1, 1 / (1 - z₀ * t)) z₀ := by
  obtain ⟨ε, hε, hball, δ, hδ, hcota⟩ := cota_uniforme z₀ hz₀
  have hs : closedBall z₀ ε ∈ 𝓝 z₀ := closedBall_mem_nhds z₀ hε
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) 1 → ∀ z ∈ closedBall z₀ ε,
      ‖1 / (1 - z * (t : ℂ))‖ ≤ 1 / δ := by
    refine ae_of_all _ fun t ht z hz => ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hδ (hcota z hz t ⟨ht.1.le, ht.2⟩)
  have hdiff : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) 1 → ∀ z ∈ closedBall z₀ ε,
      HasDerivAt (fun x => f x t) (1 / (1 - z * (t : ℂ))) z := by
    refine ae_of_all _ fun t ht z hz => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact derivada_integrando z t (corte z (hball hz) t ht.1.le ht.2) ht.1.ne'
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := fun z t => 1 / (1 - z * (t : ℂ))) (bound := fun _ => 1 / δ) (μ := volume)
    (a := 0) (b := 1) hs
    (Eventually.of_forall fun z => (by unfold f; fun_prop : Measurable (f z)).aestronglyMeasurable)
    (integravel z₀ hz₀)
    ((by fun_prop : Measurable fun t : ℝ => 1 / (1 - z₀ * (t : ℂ))).aestronglyMeasurable)
    hbound intervalIntegrable_const hdiff
  exact key.2

/-- ∫₀¹ dt/(1 − z·t) = −log(1 − z)/z. -/
theorem integral_inverso (z : ℂ) (hz : z ∈ D) (hz0 : z ≠ 0) :
    ∫ t in (0 : ℝ)..1, 1 / (1 - z * t) = -Complex.log (1 - z) / z := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => -Complex.log (1 - z * r) / z) (1 / (1 - z * s)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hc := corte z hz s hs.1 hs.2
    have h := (derivada_g z s hc).div_const z
    have e : z / (1 - z * (s : ℂ)) / z = 1 / (1 - z * s) := by rw [div_right_comm, div_self hz0]
    rw [e] at h
    exact h
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 - z * (t : ℂ))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hne : 1 - z * (s : ℂ) ≠ 0 := slitPlane_ne_zero (corte z hz s hs.1 hs.2)
    have hg : ContinuousAt (fun t : ℝ => 1 - z * (t : ℂ)) s := by fun_prop
    exact (continuousAt_const.div hg hne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **A etapa 3**: no domínio, fora do zero, F'(z) = −log(1 − z)/z. -/
theorem F_derivada_log (z : ℂ) (hz : z ∈ D) (hz0 : z ≠ 0) :
    HasDerivAt F (-Complex.log (1 - z) / z) z := by
  rw [← integral_inverso z hz hz0]
  exact F_derivada z hz

/-! ## Etapa 4: na borda do círculo, F é o Li₂ (menos no ponto 1) (A105) -/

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
    (F_derivada w (borda_em_D w (mem_closedBall_zero_iff.mp hw.1)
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
