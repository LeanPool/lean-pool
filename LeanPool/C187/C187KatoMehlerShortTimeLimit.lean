/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoMehlerShortTime
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Positivity

/-! # Kato Mehler short time limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

/-- On compact displacements, the exact center estimate gives vanishing
uniform short-time tails for any integrand with a widened Gaussian
majorant. In Lemma 5 the nonnegative power of time is at most one on
this interval, once the separate derivative Gaussian estimate is given. -/
theorem tendsto_uniform_mehlerCenter_short_time_of_gaussian_bound
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ωx ωy c : ℝ} (hx : 0 ≤ ωx) (hy : 0 ≤ ωy) (hc : 0 < c)
    {K : Set KatoPlane} (hK : IsCompact K) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (E : ℝ → KatoPlane → ℝ≥0∞)
    (hmajor : ∀ a ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
      E t a ≤ C * pairHeatAverage w (c * t) (mehlerCenter ωx ωy t a)) :
    Tendsto (fun T : ℝ => ⨆ a : K, ∫⁻ t in Ioc 0 T, E t a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Q : KatoPlane → ℝ := fun a => (ωx * a.1) ^ 2 + (ωy * a.2) ^ 2
  have hQ : Continuous Q := by dsimp [Q]; fun_prop
  obtain ⟨M, hM⟩ := hK.bddAbove_image hQ.continuousOn
  let B := ENNReal.ofReal (2 * Real.exp (M / (4 * c)))
  let D := ENNReal.ofReal (2 * c)⁻¹
  have hc' : 0 < 2 * c := by positivity
  have hscale : Tendsto (fun t : ℝ => (2 * c) * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous (fun t : ℝ => (2 * c) * t) := by fun_prop
      simpa only [mul_zero] using hcont.continuousAt (x := (0 : ℝ))
          |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      exact mul_pos hc' ht
  have htimes {d : ℝ≥0∞} (hd : d ≠ ∞) {f : ℝ → ℝ≥0∞}
      (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0)) :
      Tendsto (fun T => d * f T) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((ENNReal.continuous_const_mul hd).continuousAt.tendsto.comp hf)
  have hup := htimes hC (htimes (d := B) ENNReal.ofReal_ne_top
    (htimes (d := D) ENNReal.ofReal_ne_top (hKato.comp hscale)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with T hT
  apply iSup_le
  intro a
  have hbound := mehlerCenter_short_time_kato_bound hw hx hy hc hT.2.le (a : KatoPlane)
  have hQB : ENNReal.ofReal (2 * Real.exp (Q a / (4 * c))) ≤ B := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (hM (mem_image_of_mem Q a.property)) (by positivity)
  have htest : Measurable (fun t => pairHeatAverage w (c * t) (mehlerCenter ωx ωy t a)) := by
    let f : ℝ × KatoPlane → ℝ≥0∞ := fun p => relativeHeat (c * p.1)
      (mehlerCenter ωx ωy p.1 a - p.2) * ENNReal.ofReal |w p.2|
    have hf : Measurable f := by
      unfold f relativeHeat mehlerCenter Mehler.drift
      fun_prop
    exact hf.lintegral_prod_right'
  calc
    _ ≤ ∫⁻ t in Ioc 0 T, C * pairHeatAverage w (c * t) (mehlerCenter ωx ωy t a) :=
      setLIntegral_mono' measurableSet_Ioc (fun t ht => hmajor a a.property t ⟨ht.1,
          ht.2.trans hT.2.le⟩)
    _ = C * ∫⁻ t in Ioc 0 T, pairHeatAverage w (c * t) (mehlerCenter ωx ωy t a) :=
      lintegral_const_mul C htest
    _ ≤ C * (B * (D * planarKato w (2 * c * T))) :=
      mul_le_mul_right (hbound.trans (mul_le_mul_left hQB _)) _

end C187.PassB
