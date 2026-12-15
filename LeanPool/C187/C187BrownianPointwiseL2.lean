/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianPathL2

/-! Pointwise control and independence of terminal representatives for the exact path law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L
local notation "μB" => configBrownianMeasure L
local notation "μX" => (volume : Measure X)

private theorem measurable_fixed_endpoint (a : X) (T : ℝ) :
    Measurable (continuousConfigBrownian a T.toNNReal) :=
  (measurable_continuousConfigBrownian a).comp (measurable_const.prodMk measurable_id)

/-- Any two Lebesgue representatives agree at each fixed positive-time path expectation. -/
theorem continuousConfigBrownianFeynmanKacValue_congr_ae_terminal
    {T : ℝ} (hT : 0 < T) (a : X) (V : X → ℝ) {F G : X → ℝ} (hFG : F =ᵐ[μX] G) :
    continuousConfigBrownianFeynmanKacValue a T V F =
      continuousConfigBrownianFeynmanKacValue a T V G := by
  have habs : ((μB).map (continuousConfigBrownian a T.toNNReal)) ≪ μX :=
    (continuousConfigBrownian_endpoint_le_peak hT a).absolutelyContinuous.trans
      Measure.smul_absolutelyContinuous
  have hEnd : ∀ᵐ ω ∂μB, F (continuousConfigBrownian a T.toNNReal ω) =
      G (continuousConfigBrownian a T.toNNReal ω) :=
    ae_eq_comp (measurable_fixed_endpoint a T).aemeasurable (habs.ae_eq hFG)
  unfold continuousConfigBrownianFeynmanKacValue
  apply integral_congr_ae
  exact hEnd.mono fun ω hω => congrArg (Real.exp (-continuousConfigBrownianAction a T V ω) * ·) hω

/-- At one starting point, the squared expectation is at most the weight second moment times
the peak free density and the squared spatial norm of the terminal. -/
theorem sq_continuousConfigBrownianFeynmanKacValue_le_of_sqMoment
    {T : ℝ} (hT : 0 < T) {V F : X → ℝ} (hV : Measurable V) (hF : Measurable F)
    (hF₂ : MemLp F 2 μX) (a : X) {C : ℝ} (hC : 0 ≤ C)
    (hweight : (∫⁻ ω, ENNReal.ofReal
      ((Real.exp (-continuousConfigBrownianAction a T V ω)) ^ 2) ∂μB) ≤ ENNReal.ofReal C) :
    |continuousConfigBrownianFeynmanKacValue a T V F| ^ 2 ≤
      C * (((2 : ℝ) * Real.pi * T)⁻¹ ^ L) * (∫ x, F x ^ 2 ∂μX) := by
  let W (ω : Ω) := Real.exp (-continuousConfigBrownianAction a T V ω)
  let E := continuousConfigBrownian a T.toNNReal
  let Y (ω : Ω) := F (E ω)
  let D : ℝ := ((2 : ℝ) * Real.pi * T)⁻¹ ^ L
  have hD : 0 ≤ D := pow_nonneg (inv_nonneg.mpr (by positivity)) _
  have hE : Measurable E := measurable_fixed_endpoint a T
  have hBjoint : Measurable (fun p : Ω × ℝ => continuousConfigBrownian a p.2.toNNReal p.1) :=
    (measurable_continuousConfigBrownian a).comp
      (measurable_snd.real_toNNReal.prodMk measurable_fst)
  have hAct : Measurable (continuousConfigBrownianAction a T V) :=
    (hV.comp hBjoint).stronglyMeasurable.integral_prod_right'.measurable
  have hWm : Measurable W := Real.continuous_exp.measurable.comp hAct.neg
  have hWi : MemLp W 2 μB := by
    apply (memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).2
    apply (lintegral_ofReal_ne_top_iff_integrable (hWm.pow_const (2 : ℕ)).aestronglyMeasurable
      (ae_of_all μB fun ω => sq_nonneg (W ω))).1
    exact (hweight.trans_lt ENNReal.ofReal_lt_top).ne
  have hdom : (μB).map E ≤ ENNReal.ofReal D • μX := continuousConfigBrownian_endpoint_le_peak hT a
  have hYi : MemLp Y 2 μB :=
    (hF₂.of_measure_le_smul ENNReal.ofReal_ne_top hdom).comp_of_map hE.aemeasurable
  let A := ∫ ω, W ω ^ 2 ∂μB
  let B := ∫ ω, Y ω ^ 2 ∂μB
  have hA₀ : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB₀ : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hA : A ≤ C := by
    change (∫ ω, W ω ^ 2 ∂μB) ≤ C
    apply (ENNReal.ofReal_le_ofReal_iff hC).1
    rw [ofReal_integral_eq_lintegral_ofReal hWi.integrable_sq
      (ae_of_all μB fun _ => sq_nonneg _)]
    exact hweight
  have hB : B ≤ D * (∫ x, F x ^ 2 ∂μX) := by
    have hi : Integrable (fun x => F x ^ 2) (ENNReal.ofReal D • μX) :=
      hF₂.integrable_sq.smul_measure ENNReal.ofReal_ne_top
    calc
      _ = ∫ x, F x ^ 2 ∂((μB).map E) :=
        (integral_map hE.aemeasurable (hF.pow_const (2 : ℕ)).aestronglyMeasurable).symm
      _ ≤ ∫ x, F x ^ 2 ∂(ENNReal.ofReal D • μX) :=
        integral_mono_measure hdom (ae_of_all _ fun _ => sq_nonneg _) hi
      _ = _ := by simp only [integral_smul_measure, ENNReal.toReal_ofReal hD, smul_eq_mul]
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (hTwo.symm ▸ hWi) (hTwo.symm ▸ hYi)
  have hBound : ‖continuousConfigBrownianFeynmanKacValue a T V F‖ ≤ Real.sqrt A * Real.sqrt B := by
    change ‖∫ ω, W ω * Y ω ∂μB‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [A, B, norm_mul, Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs,
      sq_abs] using hHolder
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBound 2
    _ = A * B := by rw [mul_pow, Real.sq_sqrt hA₀, Real.sq_sqrt hB₀]
    _ ≤ C * B := mul_le_mul_of_nonneg_right hA hB₀
    _ ≤ C * (D * (∫ x, F x ^ 2 ∂μX)) := mul_le_mul_of_nonneg_left hB hC
    _ = _ := (mul_assoc _ _ _).symm

/-- The exact signed Kato path law gives a positive-time pointwise L² bound. -/
theorem sq_continuousConfigBrownianFeynmanKacValue_le
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U : X → ℝ} (hU : Continuous U) (hU₀ : ∀ x, 0 ≤ U x) (g : ℝ) :
    ∃ r > 0, ∀ T : ℝ, 0 < T → ∀ F : X → ℝ, Measurable F → MemLp F 2 μX → ∀ a : X,
      |continuousConfigBrownianFeynmanKacValue a T (fun x => U x + g * pairPotential w x) F| ^ 2 ≤
        (2 * Real.exp (r * T)) * (((2 : ℝ) * Real.pi * T)⁻¹ ^ L) * (∫ x, F x ^ 2 ∂μX) := by
  obtain ⟨r, hr, hm⟩ := continuousConfigBrownianFeynmanKac_sqMoment hw hKato hU hU₀ g
  refine ⟨r, hr, fun T hT F hF hF₂ a => ?_⟩
  exact sq_continuousConfigBrownianFeynmanKacValue_le_of_sqMoment hT
    (hU.measurable.add ((measurable_pairPotential hw).const_mul g)) hF hF₂ a
    (by positivity) (hm T hT.le a)

end C187.PassB
