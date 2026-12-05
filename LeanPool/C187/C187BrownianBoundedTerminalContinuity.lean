/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianSignedSpatialWeight
public import LeanPool.C187.C187BrownianTrapContinuity
public import LeanPool.C187.C187PlanarSpatialContinuity

/-! The literal uncut Feynman–Kac action is continuous on bounded continuous terminals. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace C187.PassB

variable {L : ℕ}
local notation "Cfg" => KatoConfiguration L
local notation "Path" => BrownianConfigurationPaths L
local notation "μP" => configBrownianMeasure L

theorem continuousConfigBrownianFeynmanKac_pair_factor {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U F : Cfg → ℝ} (hU : Continuous U) (g T : ℝ) (hT : 0 ≤ T) (a : Cfg) :
    continuousConfigBrownianFeynmanKacValue a T (fun x => U x + g * pairPotential w x) F =
      ∫ ω, Real.exp (brownianPairExponent w g T a ω) *
        (Real.exp (-continuousConfigBrownianAction a T U ω) *
          F (continuousConfigBrownian a T.toNNReal ω)) ∂μP := by
  unfold continuousConfigBrownianFeynmanKacValue
  apply integral_congr_ae
  filter_upwards [ae_integrableOn_continuousConfigBrownian_pairPotential hw hKato T hT a] with ω hω
  let B (s : ℝ) := continuousConfigBrownian a s.toNNReal ω
  have hB : Continuous B := (continuous_continuousConfigBrownian a ω).comp continuous_real_toNNReal
  have hI := (hU.comp hB).integrableOn_Icc (μ := volume) (a := 0) (b := T)
  have hSum : continuousConfigBrownianAction a T (fun x => U x + g * pairPotential w x) ω =
      continuousConfigBrownianAction a T U ω +
        g * continuousConfigBrownianAction a T (pairPotential w) ω := by
    unfold continuousConfigBrownianAction
    calc
      _ = (∫ s in Set.Icc 0 T, U (B s)) + ∫ s in Set.Icc 0 T, g * pairPotential w (B s) :=
        integral_add hI (hω.const_mul g)
      _ = _ := by rw [integral_const_mul]
  rw [hSum, neg_add, Real.exp_add]
  simp only [brownianPairExponent, neg_mul, mul_assoc, mul_left_comm]

/-- Spatial continuity of the actual positive-time Brownian expectation for a
bounded continuous terminal, using the signed path factor and the nonnegative trap. -/
theorem continuous_uncut_feynmanKac_of_bounded_terminal {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U F : Cfg → ℝ} (hU : Continuous U) (hU₀ : ∀ x, 0 ≤ U x)
    (hF : Continuous F) {m : ℝ} (hFmax : ∀ x, |F x| ≤ m)
    (g T : ℝ) (hT : 0 < T) :
    Continuous (fun a : Cfg =>
      continuousConfigBrownianFeynmanKacValue a T (fun x => U x + g * pairPotential w x) F) := by
  let P (b : Cfg) := continuousConfigBrownianFeynmanKacValue b T (fun x => U x + g *
      pairPotential w x) F
  let W (b : Cfg) (ω : Path) := Real.exp (brownianPairExponent w g T b ω)
  let Q (b : Cfg) (ω : Path) := Real.exp (-continuousConfigBrownianAction b T U ω) *
    F (continuousConfigBrownian b T.toNNReal ω)
  have hP (b : Cfg) : P b = ∫ ω, W b ω * Q b ω ∂μP :=
    continuousConfigBrownianFeynmanKac_pair_factor hw hKato hU g T hT.le b
  have hW (b : Cfg) : Integrable (W b) μP :=
    integrable_exp_brownianPairExponent hw hKato g T hT.le b
  have hQ (b : Cfg) : Measurable (Q b) := by
    have hAction := measurable_brownian_action_at hU.measurable b T
    have hEnd : Measurable (continuousConfigBrownian b T.toNNReal) :=
      (measurable_continuousConfigBrownian b).comp (measurable_const.prodMk measurable_id)
    exact (hAction.neg.exp).mul (hF.measurable.comp hEnd)
  have hAbs (b : Cfg) (ω : Path) : ‖Q b ω‖ ≤ m := by
    simpa only [Real.norm_eq_abs] using abs_continuousConfigBrownian_trap_terminal_le hU₀ hFmax
        b T ω
  change Continuous P
  apply continuous_iff_continuousAt.2
  intro a
  let D (b : Cfg) := ∫ ω, W a ω * Q b ω ∂μP
  let E (b : Cfg) := ∫ ω, (W b ω - W a ω) * Q b ω ∂μP
  have hInt (b c : Cfg) : Integrable (fun ω => W b ω * Q c ω) μP :=
    ((hW b).norm.const_mul m).mono' ((hW b).aestronglyMeasurable.mul (hQ c).aestronglyMeasurable)
      (ae_of_all μP fun ω => by
        rw [norm_mul]
        exact mul_comm m _ ▸ mul_le_mul_of_nonneg_left (hAbs c ω) (norm_nonneg _))
  have hErrInt (b : Cfg) : Integrable (fun ω => (W b ω - W a ω) * Q b ω) μP := by
    have hEq : (fun ω => (W b ω - W a ω) * Q b ω) =
        (fun ω => W b ω * Q b ω) - (fun ω => W a ω * Q b ω) := by
      funext ω
      exact sub_mul _ _ _
    rw [hEq]
    exact (hInt b b).sub (hInt a b)
  have hSum (b : Cfg) : D b + E b = P b := by
    rw [hP b]
    change (∫ ω, W a ω * Q b ω ∂μP) + (∫ ω, (W b ω - W a ω) * Q b ω ∂μP) = _
    rw [← integral_add (hInt a b) (hErrInt b)]
    apply integral_congr_ae
    exact ae_of_all μP fun _ => by ring
  have hD : Tendsto D (𝓝 a) (𝓝 (D a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => m * ‖W a ω‖)
      (Eventually.of_forall fun b => (hInt a b).aestronglyMeasurable) ?_
      ((hW a).norm.const_mul m) ?_
    · exact Eventually.of_forall fun b => ae_of_all μP fun ω => by
        rw [norm_mul, mul_comm m]
        exact mul_le_mul_of_nonneg_left (hAbs b ω) (norm_nonneg _)
    · exact ae_of_all μP fun ω =>
        ((continuous_continuousConfigBrownian_trap_terminal hU hF T ω).tendsto a).const_mul (W a ω)
  have hShift (z : KatoPlane) := tendsto_lintegral_pairHeatAverage_translate_sub hw hKato hT z
  have hL := tendsto_integral_abs_signedPairWeight_difference hw hKato g T hT.le hShift a
  have hEbound (b : Cfg) : ‖E b‖ ≤ m * (∫ ω, |W b ω - W a ω| ∂μP) := by
    have hAbsi : Integrable (fun ω => m * |W b ω - W a ω|) μP := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hW b).sub (hW a)).norm.const_mul m
    calc
      _ ≤ ∫ ω, ‖(W b ω - W a ω) * Q b ω‖ ∂μP := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, m * |W b ω - W a ω| ∂μP := by
        apply integral_mono (hErrInt b).norm hAbsi
        intro ω
        change ‖(W b ω - W a ω) * Q b ω‖ ≤ m * |W b ω - W a ω|
        rw [norm_mul, Real.norm_eq_abs (W b ω - W a ω), mul_comm m]
        exact mul_le_mul_of_nonneg_left (hAbs b ω) (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  have hE : Tendsto E (𝓝 a) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => norm_nonneg _) hEbound
    simpa only [W, mul_zero] using hL.const_mul m
  have hPa : P a = D a := hP a
  change Tendsto P (𝓝 a) (𝓝 (P a))
  rw [hPa]
  simpa only [add_zero] using (hD.add hE).congr hSum

end C187.PassB
