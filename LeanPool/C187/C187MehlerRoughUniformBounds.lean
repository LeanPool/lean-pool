/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerRoughMiddleLimit

/-! The quantitative compact short-time bound and common finite Gaussian
bound apply uniformly to the actual mollification errors. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

open Mehler

theorem pairHeatAverage_sub_le {u v : KatoPlane → ℝ}
    (hu : Measurable u) (_hv : Measurable v) (s : ℝ) (a : KatoPlane) :
    pairHeatAverage (fun x => u x - v x) s a ≤ pairHeatAverage u s a + pairHeatAverage v s a := by
  let F (x : KatoPlane) := relativeHeat s (a-x) * ENNReal.ofReal |u x|
  let G (x : KatoPlane) := relativeHeat s (a-x) * ENNReal.ofReal |v x|
  have hm : Measurable F := by unfold F relativeHeat; fun_prop
  calc
    _ ≤ ∫⁻ x, F x + G x := by
      refine lintegral_mono (fun x => ?_)
      change relativeHeat s (a-x) * ENNReal.ofReal |u x - v x| ≤ F x + G x
      dsimp only [F, G]
      rw [← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (abs_sub _ _)) _
    _ = _ := lintegral_add_left hm G

theorem planarKato_sub_le {u v : KatoPlane → ℝ}
    (hu : Measurable u) (hv : Measurable v) (T : ℝ) :
    planarKato (fun x => u x - v x) T ≤ planarKato u T + planarKato v T := by
  apply iSup_le
  intro a
  calc
    _ ≤ ∫⁻ t in Ioc 0 T, pairHeatAverage u t a + pairHeatAverage v t a :=
      lintegral_mono (fun t => pairHeatAverage_sub_le hu hv t a)
    _ = (∫⁻ t in Ioc 0 T, pairHeatAverage u t a) + ∫⁻ t in Ioc 0 T, pairHeatAverage v t a :=
      lintegral_add_left (measurable_pairHeatAverage hu a) _
    _ ≤ _ := add_le_add (le_iSup (fun b => ∫⁻ t in Ioc 0 T, pairHeatAverage u t b) a)
      (le_iSup (fun b => ∫⁻ t in Ioc 0 T, pairHeatAverage v t b) a)

attribute [local irreducible] pairHeatAverage relativeHeat planarKato
    mehlerMixedGaussianDerivative in
theorem absoluteMehlerResponse_short_tail_le_kato
    (k : ℕ) (hk : 2 ≤ k) {ωx ωy δ : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 ≤ δ)
    {K : Set KatoPlane} (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (d : KatoPlane → ℝ), Measurable d → ∀ T ≤ (1 : ℝ), ∀ a ∈ K,
      (∫⁻ t in Ioc 0 T, absoluteMehlerResponseIntegrand ωx ωy δ k d t a) ≤
        C * planarKato d (4*T) := by
  obtain ⟨A, hA, hJet⟩ := mehlerMixedGaussianDerivative_short_time_bound k hk hx hy hδ
  let Q (a : KatoPlane) := (ωx*a.1)^2 + (ωy*a.2)^2
  have hQ : Continuous Q := by unfold Q; fun_prop
  obtain ⟨M, hM⟩ := hK.bddAbove_image hQ.continuousOn
  let B := ENNReal.ofReal (2 * Real.exp (M / (4*(2 : ℝ))))
  let D := ENNReal.ofReal ((4 : ℝ)⁻¹)
  refine ⟨A*B*D, ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr
      hA) ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top, fun d hd T hT a ha => ?_⟩
  have hB : ENNReal.ofReal (2 * Real.exp (Q a / (4*(2 : ℝ)))) ≤ B := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (hM (mem_image_of_mem Q ha)) (by positivity))) zero_le_two
  have hMajor (t : ℝ) (ht : t ∈ Ioc 0 T) :
      absoluteMehlerResponseIntegrand ωx ωy δ k d t a ≤
        A * pairHeatAverage d (2*t) (mehlerCenter ωx ωy t a) := by
    have hMeas : Measurable (fun z : KatoPlane =>
        relativeHeat (2*t) (mehlerCenter ωx ωy t a-z) * ENNReal.ofReal |d z|) := by
      unfold relativeHeat
      fun_prop
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT⟩
    have hp : ENNReal.ofReal (Real.sqrt t ^ (k-2)) ≤ 1 := by
      have h := pow_le_one₀ (Real.sqrt_nonneg t) (Real.sqrt_le_one.mpr ht'.2) (n := k-2)
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h
    unfold absoluteMehlerResponseIntegrand pairHeatAverage
    rw [← lintegral_const_mul A hMeas]
    refine lintegral_mono (fun z => ?_)
    rw [← mul_assoc]
    exact mul_le_mul_left ((hJet t ht' (mehlerCenter ωx ωy t a-z)).trans
      (mul_le_of_le_one_left' hp)) _
  have hMov : Measurable (fun t => pairHeatAverage d (2*t) (mehlerCenter ωx ωy t a)) := by
    let f (p : ℝ × KatoPlane) := relativeHeat (2*p.1) (mehlerCenter ωx ωy p.1 a-p.2) *
      ENNReal.ofReal |d p.2|
    have hF : Measurable f := by unfold f relativeHeat mehlerCenter drift; fun_prop
    simpa only [pairHeatAverage, f] using hF.lintegral_prod_right' (ν := (volume :
        Measure KatoPlane))
  calc
    _ ≤ ∫⁻ t in Ioc 0 T, A * pairHeatAverage d (2*t) (mehlerCenter ωx ωy t a) :=
      setLIntegral_mono' measurableSet_Ioc hMajor
    _ = A * ∫⁻ t in Ioc 0 T, pairHeatAverage d (2*t) (mehlerCenter ωx ωy t a) :=
      lintegral_const_mul A hMov
    _ ≤ A * (B * (D * planarKato d (4*T))) := by
      apply mul_le_mul_right
      have hh := mehlerCenter_short_time_kato_bound hd hx.le hy.le
        (c := (2 : ℝ)) (by positivity) hT a
      have hh' := hh.trans (mul_le_mul_left hB _)
      simpa only [D, show (2 : ℝ)*2 = 4 by norm_num] using hh'
    _ = _ := by ac_rfl

end C187.PassB
