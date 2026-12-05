/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianActionSpatialL1
public import LeanPool.C187.C187BrownianExponentialContinuity
public import LeanPool.C187.C187BrownianPathL2

/-! Real L¹ continuity of the exact signed pair weight on coupled paths. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace C187.PassB

variable {L : ℕ}
local notation "Cfg" => KatoConfiguration L
local notation "Path" => BrownianConfigurationPaths L
local notation "μP" => configBrownianMeasure L

/-- Signed pair exponent of the actual Brownian action. -/
noncomputable def brownianPairExponent (w : KatoPlane → ℝ) (g T : ℝ)
    (a : Cfg) (ω : Path) : ℝ :=
  -g * continuousConfigBrownianAction a T (pairPotential w) ω

private theorem measurable_brownianPairExponent {w : KatoPlane → ℝ} (hw : Measurable w)
    (g T : ℝ) (a : Cfg) : Measurable (brownianPairExponent w g T a) :=
  (measurable_brownian_action_at (L := L) (measurable_pairPotential (L := L) hw) a T).const_mul (-g)

theorem exists_integral_exp_two_pairExponent_bound {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (g T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ a : Cfg, Integrable (fun ω => Real.exp (2 * brownianPairExponent w g T a ω)) μP ∧
      (∫ ω, Real.exp (2 * brownianPairExponent w g T a ω) ∂μP) ≤ C := by
  have hMoment := continuousConfigBrownianFeynmanKac_sqMoment (L := L) hw hKato
    (U := fun _ => 0) continuous_const (fun _ => le_rfl) g
  rcases hMoment with ⟨r, _, hB⟩
  let C := 2 * Real.exp (r * T)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, fun a => ?_⟩
  have he (ω : Path) : Real.exp (2 * brownianPairExponent w g T a ω) =
      (Real.exp (-continuousConfigBrownianAction a T (fun x => 0 + g * pairPotential w x) ω)) ^
          2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    unfold brownianPairExponent continuousConfigBrownianAction
    simp only [zero_add, integral_const_mul]
    ring
  have hL : (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * brownianPairExponent w g T a ω)) ∂μP) ≤
      ENNReal.ofReal C := by
    simp_rw [he]
    exact hB T hT a
  have hM := ((measurable_brownianPairExponent hw g T a).const_mul 2).exp
  have h₀ := ae_of_all μP fun ω => (Real.exp_pos (2 * brownianPairExponent w g T a ω)).le
  have hI : Integrable (fun ω => Real.exp (2 * brownianPairExponent w g T a ω)) μP :=
    (lintegral_ofReal_ne_top_iff_integrable hM.aestronglyMeasurable h₀).1
      (hL.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hI, (ENNReal.ofReal_le_ofReal_iff hC).1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hI h₀]
  exact hL

theorem integrable_exp_brownianPairExponent {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (g T : ℝ) (hT : 0 ≤ T) (a : Cfg) :
    Integrable (fun ω => Real.exp (brownianPairExponent w g T a ω)) μP := by
  obtain ⟨_, hC⟩ := exists_integral_exp_two_pairExponent_bound (L := L) hw hKato g T hT
  refine ((integrable_const (1 : ℝ)).add (hC a).1).mono_nonneg
    (measurable_brownianPairExponent hw g T a).exp.aestronglyMeasurable
    (ae_of_all μP fun _ => (Real.exp_pos _).le) ?_
  refine ae_of_all μP fun ω => ?_
  let z := brownianPairExponent w g T a ω
  change Real.exp z ≤ 1 + Real.exp (2 * z)
  rw [two_mul, Real.exp_add]
  nlinarith only [sq_nonneg (Real.exp z - 1 / 2)]

/-- The exact exponential pair factor is continuous in the mean absolute norm. -/
theorem tendsto_integral_abs_signedPairWeight_difference {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (g T : ℝ) (hT : 0 ≤ T)
    (hShift : ∀ z : KatoPlane, Tendsto
      (fun h : KatoPlane => ∫⁻ s in Set.Ioc 0 T,
        pairHeatAverage (fun y => w (y + h) - w y) s z) (𝓝 0) (𝓝 0))
    (a : Cfg) :
    Tendsto (fun b : Cfg => ∫ ω,
      |Real.exp (brownianPairExponent w g T b ω) - Real.exp (brownianPairExponent w g T a ω)| ∂μP)
      (𝓝 a) (𝓝 0) := by
  let u (b : Cfg) := brownianPairExponent w g T b
  have hU (b : Cfg) : Measurable (u b) := measurable_brownianPairExponent hw g T b
  have hInt (b : Cfg) : Integrable (u b) μP :=
    (integrable_continuousConfigBrownianAction_pairPotential hw hKato T hT b).const_mul (-g)
  have hD (b : Cfg) : Integrable (fun ω => |u b ω - u a ω|) μP := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hInt b).sub (hInt a)).norm
  obtain ⟨C, hB⟩ := exists_integral_exp_two_pairExponent_bound (L := L) hw hKato g T hT
  refine tendsto_integral_abs_exp_sub_of_l1 hU (hU a) hD
    (fun b => (hB b).1) (hB a).1 (K := C) (fun b => (hB b).2) (hB a).2 ?_
  have hPair := tendsto_integral_abs_continuousConfigBrownianAction_difference hw hKato T hT
      hShift a
  have hE (b : Cfg) (ω : Path) : |u b ω - u a ω| =
      |g| * |continuousConfigBrownianAction b T (pairPotential w) ω -
        continuousConfigBrownianAction a T (pairPotential w) ω| := by
    change |(-g) * _ - (-g) * _| = _
    rw [← mul_sub, abs_mul, abs_neg]
  have hL := hPair.const_mul |g|
  rw [mul_zero] at hL
  refine hL.congr ?_
  intro b
  change |g| * _ = ∫ ω, |u b ω - u a ω| ∂μP
  simp_rw [hE, integral_const_mul]

end C187.PassB
