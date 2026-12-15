/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BoundedSignedPathLaplace
public import LeanPool.C187.C187PathJointMeasurable

/-! Real time Laplace transforms for the native weighted Brownian action. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace C187.PassB

private theorem toReal_nested_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (ν : Measure ℝ)
    {F : ℝ × Ω → ℝ≥0∞} (hF : Measurable F) (hFfin : ∀ z, F z ≠ ∞)
    {d : ℝ → ℝ} (hd : Measurable d) (hdpos : ∀ t, 0 ≤ d t)
    (hfin : (∫⁻ t, ENNReal.ofReal (d t) * (∫⁻ ω, F (t, ω) ∂μ) ∂ν) ≠ ∞) :
    let K : ℝ → ℝ := fun t => d t * (∫ ω, (F (t, ω)).toReal ∂μ)
    Integrable K ν ∧
      (∫⁻ t, ENNReal.ofReal (d t) * (∫⁻ ω, F (t, ω) ∂μ) ∂ν).toReal = ∫ t, K t ∂ν := by
  intro K
  let M (t : ℝ) := ∫⁻ ω, F (t, ω) ∂μ
  let U (t : ℝ) := ENNReal.ofReal (d t) * M t
  have hM : Measurable M := hF.lintegral_prod_right' (ν := μ)
  have hU : Measurable U := hd.ennreal_ofReal.mul hM
  have hinner (t : ℝ) : (M t).toReal = ∫ ω, (F (t, ω)).toReal ∂μ := by
    have hm : Measurable (fun ω => (F (t, ω)).toReal) :=
      hF.ennreal_toReal.comp measurable_prodMk_left
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      hm.aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    exact lintegral_congr (fun ω => (ENNReal.ofReal_toReal (hFfin (t,ω))).symm)
  have heq (t : ℝ) : (U t).toReal = K t := by
    change (ENNReal.ofReal (d t) * M t).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hdpos t), hinner]
  have hfin' : (∫⁻ t, U t ∂ν) ≠ ∞ := hfin
  have hI := integrable_toReal_of_lintegral_ne_top hU.aemeasurable hfin'
  refine ⟨hI.congr (ae_of_all _ heq), ?_⟩
  calc
    _ = ∫ t, (U t).toReal ∂ν := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
        hU.ennreal_toReal.aestronglyMeasurable]
      apply congrArg ENNReal.toReal
      apply lintegral_congr_ae
      exact (ae_lt_top hU hfin').mono fun t ht => (ENNReal.ofReal_toReal ht.ne).symm
    _ = _ := integral_congr_ae (ae_of_all _ heq)

attribute [local irreducible] configSignedPathLaplace continuousConfigBrownianFeynmanKacValue in
/-- Read the nonnegative path transform as a real integral in time on its exact path law. -/
theorem configSignedPathLaplace_real {L : ℕ} (a : KatoConfiguration L)
    {W : KatoConfiguration L → ℝ} (hW : Measurable W)
    {F : KatoConfiguration L → ℝ≥0∞} (hF : Measurable F) (hFfin : ∀ x, F x ≠ ∞)
    (rate : ℝ) (hFin : configSignedPathLaplace W F rate a ≠ ∞) :
    let K (t : ℝ) := Real.exp (-rate * t) *
      continuousConfigBrownianFeynmanKacValue a t W (ENNReal.toReal ∘ F)
    IntegrableOn K (Ioi (0 : ℝ)) ∧
      (configSignedPathLaplace W F rate a).toReal = ∫ t in Ioi (0 : ℝ), K t := by
  intro K
  let μ := configBrownianMeasure L
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let T := ℝ × BrownianConfigurationPaths L
  let P (p : T) := continuousConfigBrownian a p.1.toNNReal p.2
  let A (p : T) := continuousConfigBrownianAction a p.1 W p.2
  let E (p : T) := Real.exp (-A p)
  let N (p : T) := ENNReal.ofReal (E p) * F (P p)
  let d (t : ℝ) := Real.exp (-rate * t)
  have hmap : Measurable (fun p : T => ((a, p.1), p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hP : Measurable P := measurable_configPath_start_time.comp hmap
  have hA : Measurable A := (measurable_brownianAction_start_time hW).comp hmap
  have hN : Measurable N := hA.neg.exp.ennreal_ofReal.mul (hF.comp hP)
  have hNfin (p : T) : N p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hFfin _)
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hmodel : configSignedPathLaplace W F rate a =
      ∫⁻ t, ENNReal.ofReal (d t) * (∫⁻ ω, N (t,ω) ∂μ) ∂ν := by
    unfold configSignedPathLaplace
    rfl
  have hfin : (∫⁻ t, ENNReal.ofReal (d t) * (∫⁻ ω, N (t,ω) ∂μ) ∂ν) ≠ ∞ :=
    hmodel ▸ hFin
  have h := toReal_nested_lintegral μ ν hN hNfin hd (fun _ => (Real.exp_pos _).le) hfin
  have hK (t : ℝ) : d t * (∫ ω, (N (t,ω)).toReal ∂μ) = K t := by
    change d t * (∫ ω, (N (t,ω)).toReal ∂μ) = d t *
      continuousConfigBrownianFeynmanKacValue a t W (ENNReal.toReal ∘ F)
    apply congrArg (d t * ·)
    unfold continuousConfigBrownianFeynmanKacValue
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    change (ENNReal.ofReal (E (t,ω)) * F (P (t,ω))).toReal =
      E (t,ω) * (F (P (t,ω))).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact ⟨h.1.congr (ae_of_all ν hK),
    (congrArg ENNReal.toReal hmodel).trans (h.2.trans (integral_congr_ae (ae_of_all ν hK)))⟩

end C187.PassB
