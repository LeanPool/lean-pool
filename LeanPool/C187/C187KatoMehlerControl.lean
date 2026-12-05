/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoPositiveTime
public import LeanPool.C187.C187PassBMehler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Kato Mehler control -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace C187.PassB

private lemma mehler_scale_mono {ω t u : ℝ} (hω : 0 < ω) (htu : t ≤ u) :
    Mehler.scale ω t ≤ Mehler.scale ω u := by
  unfold Mehler.scale
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hω' : -(2 * ω) ≤ 0 := neg_nonpos.mpr (by positivity)
  exact sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htu hω')) 1

private lemma mehler_scale_le {ω t : ℝ} (hω : 0 < ω) :
    Mehler.scale ω t ≤ (2 * ω)⁻¹ := by
  unfold Mehler.scale
  rw [← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) (by positivity)

private lemma mehler_gaussian_le_relativeHeat {sx sy sx₀ sy₀ S : ℝ}
    (hx : 0 < sx₀) (hy : 0 < sy₀) (hxs : sx₀ ≤ sx) (hys : sy₀ ≤ sy)
    (hxS : sx ≤ S) (hyS : sy ≤ S) (z : KatoPlane) :
    ENNReal.ofReal (Mehler.gaussian sx sy z.1 z.2) ≤
      ENNReal.ofReal (S / Real.sqrt (sx₀ * sy₀)) * relativeHeat S z := by
  have hx' := hx.trans_le hxs
  have hy' := hy.trans_le hys
  have hS := hx'.trans_le hxS
  unfold Mehler.gaussian relativeHeat
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ S / Real.sqrt (sx₀ * sy₀))]
  apply ENNReal.ofReal_le_ofReal
  have hfactor :
      S / Real.sqrt (sx₀ * sy₀) * (4 * Real.pi * S)⁻¹ =
        (4 * Real.pi * Real.sqrt (sx₀ * sy₀))⁻¹ := by
    have hroot : Real.sqrt (sx₀ * sy₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  rw [div_eq_inv_mul, ← mul_assoc, hfactor]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · apply inv_anti₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.sqrt_le_sqrt (mul_le_mul hxs hys hy.le hx'.le)
  · apply Real.exp_le_exp.mpr
    have harg : -(z.1 ^ 2 + z.2 ^ 2) / (4 * S) =
        -(z.1 ^ 2 / (4 * S)) - z.2 ^ 2 / (4 * S) := by ring
    rw [harg, neg_div]
    have hleft : z.1 ^ 2 / (4 * S) ≤ z.1 ^ 2 / (4 * sx) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hxS (by positivity))
    have hright : z.2 ^ 2 / (4 * S) ≤ z.2 ^ 2 / (4 * sy) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hyS (by positivity))
    linarith

/-- The exact Pass B anisotropic Mehler kernel has a uniformly bounded
absolute interaction average over all positions and all times bounded
away from zero. The proof compares against the same isotropic heat law
as the Kato modulus at the maximum limiting scale. -/
theorem uniform_mehler_pairAverage_at_positive_times {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ωx ωy ε : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (hε : 0 < ε) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ t, ε ≤ t → ∀ a : KatoPlane,
      (∫⁻ z, ENNReal.ofReal (Mehler.kernel ωx ωy t a.1 a.2 z.1 z.2) *
        ENNReal.ofReal |w z|) ≤ B := by
  let S := max (2 * ωx)⁻¹ (2 * ωy)⁻¹
  have hS : 0 < S := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨B, hB, hbound⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hS
  let c := ENNReal.ofReal (S / Real.sqrt (Mehler.scale ωx ε * Mehler.scale ωy ε))
  refine ⟨c * B, (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.ne).lt_top, fun t ht a => ?_⟩
  let b : KatoPlane := (Mehler.drift ωx t * a.1, Mehler.drift ωy t * a.2)
  have htest : Measurable (fun z : KatoPlane => relativeHeat S (b - z) *
      ENNReal.ofReal |w z|) := by
    unfold relativeHeat
    fun_prop
  calc
    _ ≤ ∫⁻ z, c * (relativeHeat S (b - z) * ENNReal.ofReal |w z|) := by
      refine lintegral_mono fun z => ?_
      rw [Mehler.kernel_eq_gaussian hx (hε.trans_le ht), ← mul_assoc]
      exact mul_le_mul_left (mehler_gaussian_le_relativeHeat (Mehler.scale_pos hx hε)
        (Mehler.scale_pos hy hε) (mehler_scale_mono hx ht) (mehler_scale_mono hy ht)
        ((mehler_scale_le hx).trans (le_max_left _ _))
        ((mehler_scale_le hy).trans (le_max_right _ _)) (b - z)) _
    _ = c * pairHeatAverage w S b := lintegral_const_mul c htest
    _ ≤ _ := mul_le_mul_right (hbound S le_rfl b) c

end C187.PassB
