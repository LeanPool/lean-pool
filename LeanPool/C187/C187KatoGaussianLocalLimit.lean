/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoPositiveTime

/-! Uniform control at a wider heat scale upgrades local L¹ convergence
to convergence against any prescribed fixed Gaussian. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace C187.PassB

private theorem relativeHeat_uniform_upper {S : ℝ} (hS : 0 < S) (p : KatoPlane) :
    relativeHeat S (-p) ≤ ENNReal.ofReal (4*Real.pi*S)⁻¹ := by
  unfold relativeHeat
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

private theorem relativeHeat_outer_le {S R : ℝ} (hS : 0 < S) (hR : 0 ≤ R)
    (p : KatoPlane) (hp : R ≤ ‖p‖) :
    relativeHeat S (-p) ≤ ENNReal.ofReal (2 * Real.exp (-(R^2)/(8*S))) * relativeHeat (2*S)
        (-p) := by
  have hNorm : R^2 ≤ p.1^2 + p.2^2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff] at hp
    rcases hp with hx | hy
    · have h := pow_le_pow_left₀ hR hx 2
      rw [sq_abs] at h
      nlinarith [sq_nonneg p.2]
    · have h := pow_le_pow_left₀ hR hy 2
      rw [sq_abs] at h
      nlinarith [sq_nonneg p.1]
  unfold relativeHeat
  rw [← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  have hfac : (4*Real.pi*S)⁻¹ = 2*(4*Real.pi*(2*S))⁻¹ := by field_simp
  rw [← hfac]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  simp only [Prod.fst_neg, Prod.snd_neg, neg_sq]
  have hs : 0 < 8*S := by positivity
  have h₁ : -(p.1^2 + p.2^2) / (4*S) =
      (-(p.1^2+p.2^2) - (p.1^2+p.2^2))/(8*S) := by ring
  have h₂ : -(R^2)/(8*S) + -(p.1^2+p.2^2)/(4*(2*S)) =
      (-(R^2) - (p.1^2+p.2^2))/(8*S) := by ring
  rw [h₁, h₂]
  exact div_le_div_of_nonneg_right (by linarith) hs.le

theorem tendsto_pairHeatAverage_of_local_L1_and_wide_bound
    {ι : Type*} {l : Filter ι} (d : ι → KatoPlane → ℝ)
    (hm : ∀ i, Measurable (d i))
    {S : ℝ} (hS : 0 < S) (B : ℝ≥0∞) (hB : B < ∞)
    (hWide : ∀ i, pairHeatAverage (d i) (2 * S) 0 ≤ B)
    (hLocal : ∀ R : ℝ, Tendsto (fun i => ∫⁻ p in closedBall (0 : KatoPlane) R,
      ENNReal.ofReal |d i p|) l (𝓝 0)) :
    Tendsto (fun i => pairHeatAverage (d i) S 0) l (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun a ha => ?_⟩
  let C := ENNReal.ofReal (4*Real.pi*S)⁻¹
  let g (R : ℝ) := ENNReal.ofReal (2 * Real.exp (-(R^2)/(8*S))) * B
  have ha' : 0 < a/2 := ENNReal.half_pos ha.ne'
  have hLt : a/2 + a/2 = a := ENNReal.add_halves a
  have hArg : Tendsto (fun R : ℝ => -(R^2)/(8*S)) atTop atBot := by
    have hs : 0 < 8*S := by positivity
    have hR : Tendsto (fun R : ℝ => R^2) atTop atTop := tendsto_pow_atTop (by decide)
    have hh := hR.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hs))
    exact hh.congr (fun R => by ring)
  have hG : Tendsto g atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_atBot.comp hArg).const_mul 2
    simp only [mul_zero] at hh
    have hE := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hh
    simpa only [g, Function.comp_def, ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (b := B) hE (Or.inr hB.ne)
  obtain ⟨R, hR, hRg⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hG.eventually
      (Iio_mem_nhds ha'))).exists
  have hInner : Tendsto (fun i => C * (∫⁻ p in closedBall (0 : KatoPlane) R,
      ENNReal.ofReal |d i p|)) l (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := C) (hLocal R) (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hInner.eventually (Iio_mem_nhds ha')] with i hi
  have hClip : pairHeatAverage (d i) S 0 ≤
      C * (∫⁻ p in closedBall (0 : KatoPlane) R, ENNReal.ofReal |d i p|) + g R := by
    let K := closedBall (0 : KatoPlane) R
    let F p := relativeHeat S (-p) * ENNReal.ofReal |d i p|
    have hKm : MeasurableSet K := measurableSet_closedBall
    have hU : (∫⁻ p in K, F p) ≤ C * (∫⁻ p in K, ENNReal.ofReal |d i p|) := by
      rw [← lintegral_const_mul _ (by fun_prop : Measurable (fun p => ENNReal.ofReal |d i p|))]
      exact lintegral_mono fun p => mul_le_mul_left (relativeHeat_uniform_upper hS p) _
    have hV : (∫⁻ p in Kᶜ, F p) ≤ g R := by
      let c := ENNReal.ofReal (2 * Real.exp (-(R^2)/(8*S)))
      have hDom (p : KatoPlane) (hp : p ∈ Kᶜ) : F p ≤
          c * (relativeHeat (2*S) (-p) * ENNReal.ofReal |d i p|) := by
        have hp' : R ≤ ‖p‖ := by
          have hN : ¬ ‖p‖ ≤ R := by simpa only [K, mem_compl_iff, mem_closedBall,
              dist_zero_right] using hp
          exact (lt_of_not_ge hN).le
        rw [← mul_assoc]
        exact mul_le_mul_left (relativeHeat_outer_le hS hR p hp') _
      calc
        _ ≤ ∫⁻ p in Kᶜ, c * (relativeHeat (2*S) (-p) * ENNReal.ofReal |d i p|) :=
          setLIntegral_mono' hKm.compl hDom
        _ ≤ ∫⁻ p, c * (relativeHeat (2*S) (-p) * ENNReal.ofReal |d i p|) :=
          setLIntegral_le_lintegral _ _
        _ = c * pairHeatAverage (d i) (2 * S) 0 := by
          rw [lintegral_const_mul _ (by unfold relativeHeat; fun_prop)]
          simp only [pairHeatAverage, zero_sub]
        _ ≤ _ := mul_le_mul_right (hWide i) c
    have hSplit : (∫⁻ p, F p) = (∫⁻ p in K, F p) + ∫⁻ p in Kᶜ, F p :=
      (lintegral_add_compl F hKm).symm
    simpa only [pairHeatAverage, zero_sub, F, K] using hSplit.le.trans (add_le_add hU hV)
  have hInf : C * (∫⁻ p in closedBall (0 : KatoPlane) R, ENNReal.ofReal |d i p|) +
      g R < a/2 + a/2 := ENNReal.add_lt_add hi hRg
  exact hClip.trans_lt (hLt ▸ hInf)

end C187.PassB
