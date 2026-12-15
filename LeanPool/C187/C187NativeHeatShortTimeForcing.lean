/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianCutoffLimit
public import LeanPool.C187.C187BrownianKatoOccupation
public import LeanPool.C187.C187PathJointMeasurable

/-! An integrated short-time bound for the literal heat forcing approximants. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

variable {L : ℕ}
local notation "Z" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L
local notation "μP" => configBrownianMeasure L

private theorem path_heat_pointwise_abs_le_free {w : KatoPlane → ℝ} (hw : Measurable w)
    {U F : Z → ℝ} (hU : ∀ a, 0 ≤ U a) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ a, |F a| ≤ M * |pairPotential w a|) (a : Z) (t : ℝ) :
    ENNReal.ofReal |continuousConfigBrownianFeynmanKacValue a t U F| ≤
      ENNReal.ofReal M * (∫⁻ y, ENNReal.ofReal |pairPotential w y| ∂configFreeLaw a
          t.toNNReal) := by
  let B := continuousConfigBrownian a t.toNNReal
  let W (p : Ω) := Real.exp (-continuousConfigBrownianAction a t U p)
  change ENNReal.ofReal |∫ p, W p * F (B p) ∂μP| ≤ _
  have hWeight (p : Ω) : 0 ≤ W p ∧ W p ≤ 1 := by
    have hAction : 0 ≤ continuousConfigBrownianAction a t U p :=
      integral_nonneg (fun z => hU (continuousConfigBrownian a z.toNNReal p))
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hAction)⟩
  have hMeas : Measurable (fun y : Z => ENNReal.ofReal |pairPotential w y|) :=
    (continuous_abs.measurable.comp (measurable_pairPotential hw)).ennreal_ofReal
  have hEndpoint : (∫⁻ p, ENNReal.ofReal |pairPotential w (B p)| ∂μP) =
      ∫⁻ y, ENNReal.ofReal |pairPotential w y| ∂configFreeLaw a t.toNNReal := by
    have law := continuousConfigBrownian_hasLaw a t.toNNReal
    rw [← law.map_eq, lintegral_map' hMeas.aemeasurable law.aemeasurable]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal |W p * F (B p)| ∂μP := by
      simpa only [Real.eNorm_eq_ofReal_abs] using eNorm_integral_le_lintegral_eNorm
        (μ := μP) (fun p => W p * F (B p))
    _ ≤ ∫⁻ p, ENNReal.ofReal M * ENNReal.ofReal |pairPotential w (B p)| ∂μP := by
      apply lintegral_mono
      intro p
      dsimp only
      rw [← ENNReal.ofReal_mul hM, abs_mul, abs_of_nonneg (hWeight p).1]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_of_le_one_left (abs_nonneg _) (hWeight p).2).trans (hF (B p)))
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hEndpoint]

/-- The uniform integrated absolute heat action at short times is bounded by
the exact Kato occupation at the same time. Any cutoff dominated by the full
absolute pair field obeys the same estimate, with no timewise supremum. -/
theorem path_heat_forcing_short_bound {w : KatoPlane → ℝ} (hw : Measurable w)
    {U F : Z → ℝ} (hU : ∀ a, 0 ≤ U a) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ a, |F a| ≤ M * |pairPotential w a|) (a : Z) (δ : ℝ) :
    (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |continuousConfigBrownianFeynmanKacValue a t U F|) ≤
      ENNReal.ofReal M * configurationKato L w δ := by
  calc
    _ ≤ ∫⁻ t in Ioc 0 δ, ENNReal.ofReal M *
        (∫⁻ y, ENNReal.ofReal |pairPotential w y| ∂configFreeLaw a t.toNNReal) :=
      lintegral_mono (path_heat_pointwise_abs_le_free hw hU hM hF a)
    _ = ENNReal.ofReal M * (∫⁻ t in Ioc 0 δ,
        ∫⁻ y, ENNReal.ofReal |pairPotential w y| ∂configFreeLaw a t.toNNReal) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (le_iSup (fun a : Z => ∫⁻ t in Ioc 0 δ,
      ∫⁻ y, ENNReal.ofReal |pairPotential w y| ∂configFreeLaw a t.toNNReal) a) _

/-- Uniform short-time convergence of the integrated, absolute cutoff heat
action follows from the actual planar Kato assumption. -/
theorem tendsto_path_heat_forcing_short {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U F : Z → ℝ} (hU : ∀ a, 0 ≤ U a) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ a, |F a| ≤ M * |pairPotential w a|) :
    Tendsto (fun δ => ⨆ a : Z,
      ∫⁻ t in Ioc 0 δ, ENNReal.ofReal |continuousConfigBrownianFeynmanKacValue a t U F|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let B := ENNReal.ofReal M * (L.choose 2 : ℝ≥0∞)
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  have hLim : Tendsto (fun δ => B * planarKato w δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := B) hKato (Or.inr hB)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le)
      fun δ => ?_
  refine iSup_le fun a => (path_heat_forcing_short_bound hw hU hM hF a δ).trans ?_
  exact (mul_le_mul_right (configurationKato_le hw δ) (ENNReal.ofReal M)).trans_eq
      (by rw [mul_assoc])

/-- The same integrated bound survives a positive-time pointwise limit of
dominated forcing cutoffs. Fatou is applied before the supremum over starts. -/
theorem path_heat_forcing_limit_short_bound {w : KatoPlane → ℝ} (hw : Measurable w)
    {U : Z → ℝ} (hUm : Measurable U) (hU : ∀ a, 0 ≤ U a) {M : ℝ} (hM : 0 ≤ M)
    (F : ℕ → Z → ℝ) (hFm : ∀ n, Measurable (F n))
    (hF : ∀ n a, |F n a| ≤ M * |pairPotential w a|)
    (q : ℝ → Z → ℝ)
    (hLim : ∀ t : ℝ, 0 < t → ∀ a : Z,
      Tendsto (fun n => continuousConfigBrownianFeynmanKacValue a t U (F n)) atTop (𝓝 (q t a)))
    (a : Z) (δ : ℝ) :
    (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |q t a|) ≤ ENNReal.ofReal M * configurationKato L w δ := by
  let p (n : ℕ) (t : ℝ) := ENNReal.ofReal |continuousConfigBrownianFeynmanKacValue a t U (F n)|
  have hMeas (n : ℕ) : Measurable (p n) := by
    let k (t : ℝ) := (a, t)
    have hk : Measurable k := measurable_const.prodMk measurable_id
    have h := (measurable_brownianFeynmanKacValue_start_time hUm (hFm n)).comp hk
    exact (continuous_abs.measurable.comp h).ennreal_ofReal
  have hEq : (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |q t a|) =
      ∫⁻ t in Ioc 0 δ, liminf (fun n => p n t) atTop := by
    apply lintegral_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have h := (ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp (hLim t
        ht.1 a)
    exact h.liminf_eq.symm
  rw [hEq]
  refine (lintegral_liminf_le (μ := volume.restrict (Ioc 0 δ)) hMeas).trans ?_
  calc
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal M * configurationKato L w δ) atTop := by
      exact liminf_le_liminf (Eventually.of_forall fun n => path_heat_forcing_short_bound hw hU
          hM (hF n) a δ)
    _ = _ := liminf_const _

end C187.PassB
