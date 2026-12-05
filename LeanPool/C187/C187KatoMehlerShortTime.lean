/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoLift
public import LeanPool.C187.C187PassBMehler
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Kato Mehler short time -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace C187.PassB

private lemma relativeHeat_add_le {s : ℝ} (hs : 0 < s) (r d : KatoPlane) :
    relativeHeat s (r + d) ≤ ENNReal.ofReal (2 * Real.exp
      ((d.1 ^ 2 + d.2 ^ 2) / (4 * s))) * relativeHeat (2 * s) r := by
  unfold relativeHeat
  rw [← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  have hfactor : (4 * Real.pi * s)⁻¹ = 2 * (4 * Real.pi * (2 * s))⁻¹ := by field_simp
  rw [← hfactor]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  change -((r.1 + d.1) ^ 2 + (r.2 + d.2) ^ 2) / (4 * s) ≤
    (d.1 ^ 2 + d.2 ^ 2) / (4 * s) + -(r.1 ^ 2 + r.2 ^ 2) / (4 * (2 * s))
  have hsq :
      (r.1 ^ 2 + r.2 ^ 2) - 2 * (d.1 ^ 2 + d.2 ^ 2) ≤
        2 * ((r.1 + d.1) ^ 2 + (r.2 + d.2) ^ 2) := by
    nlinarith [sq_nonneg (r.1 + 2 * d.1), sq_nonneg (r.2 + 2 * d.2)]
  calc
    _ = (-2 * ((r.1 + d.1) ^ 2 + (r.2 + d.2) ^ 2)) / (8 * s) := by ring
    _ ≤ (2 * (d.1 ^ 2 + d.2 ^ 2) - (r.1 ^ 2 + r.2 ^ 2)) / (8 * s) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- The actual center of the translated displacement kernel. -/
noncomputable def mehlerCenter (ωx ωy t : ℝ) (a : KatoPlane) : KatoPlane :=
  (Mehler.drift ωx t * a.1, Mehler.drift ωy t * a.2)

private lemma mehler_axis_drift_sq {ω t : ℝ} (hω : 0 ≤ ω) (ht : 0 ≤ t) (x : ℝ) :
    (Mehler.drift ω t * x - x) ^ 2 ≤ (ω * x) ^ 2 * t ^ 2 := by
  have hnonpos : Mehler.drift ω t - 1 ≤ 0 := by
    unfold Mehler.drift
    rw [sub_nonpos, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω) ht)
  have habs : |Mehler.drift ω t * x - x| ≤ ω * t * |x| := by
    rw [show Mehler.drift ω t * x - x = (Mehler.drift ω t - 1) * x by ring,
      abs_mul, abs_of_nonpos hnonpos]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold Mehler.drift
    have h := Real.one_sub_le_exp_neg (ω * t)
    rw [← neg_mul] at h
    linarith
  have hpow := pow_le_pow_left₀ (abs_nonneg (Mehler.drift ω t * x - x)) habs 2
  rw [sq_abs, mul_pow, sq_abs, mul_pow] at hpow
  calc
    _ ≤ (ω ^ 2 * t ^ 2) * x ^ 2 := hpow
    _ = _ := by ring

/-- At time at most one, the exact OU drift is absorbed by widening the
isotropic heat kernel and fixing the center before the Kato supremum. -/
theorem relativeHeat_mehlerCenter_le {ωx ωy t c : ℝ} (hx : 0 ≤ ωx) (hy : 0 ≤ ωy)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hc : 0 < c) (a z : KatoPlane) :
    relativeHeat (c * t) (mehlerCenter ωx ωy t a - z) ≤
      ENNReal.ofReal (2 * Real.exp (((ωx * a.1) ^ 2 + (ωy * a.2) ^ 2) / (4 * c))) *
        relativeHeat (2 * c * t) (a - z) := by
  let d := mehlerCenter ωx ωy t a - a
  have hshift : (a - z) + d = mehlerCenter ωx ωy t a - z := by
    dsimp [d]
    abel
  have hsq : d.1 ^ 2 + d.2 ^ 2 ≤ ((ωx * a.1) ^ 2 + (ωy * a.2) ^ 2) * t ^ 2 := by
    have hx' := mehler_axis_drift_sq hx ht.le a.1
    have hy' := mehler_axis_drift_sq hy ht.le a.2
    change (Mehler.drift ωx t * a.1 - a.1) ^ 2 +
      (Mehler.drift ωy t * a.2 - a.2) ^ 2 ≤ _
    rw [add_mul]
    exact add_le_add hx' hy'
  have hratio : (d.1 ^ 2 + d.2 ^ 2) / (4 * (c * t)) ≤
      ((ωx * a.1) ^ 2 + (ωy * a.2) ^ 2) / (4 * c) := by
    let Q := (ωx * a.1) ^ 2 + (ωy * a.2) ^ 2
    have hQt : Q * t ^ 2 ≤ Q * t :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)])
        (by dsimp [Q]; positivity)
    apply (div_le_iff₀ (by positivity : 0 < 4 * (c * t))).mpr
    calc
      _ ≤ Q * t ^ 2 := hsq
      _ ≤ Q * t := hQt
      _ = Q / (4 * c) * (4 * (c * t)) := by field_simp
  rw [← hshift, show 2 * c * t = 2 * (c * t) by ring]
  refine (relativeHeat_add_le (mul_pos hc ht) (a - z) d).trans ?_
  apply mul_le_mul_left
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      hratio) zero_le_two)

private lemma setLIntegral_time_dilation {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {c : ℝ} (hc : 0 < c) (T : ℝ) :
    (∫⁻ t in Ioc 0 T, f (c * t)) = ENNReal.ofReal c⁻¹ * ∫⁻ s in Ioc 0 (c * T), f s := by
  have h := setLIntegral_map (μ := (volume : Measure ℝ))
    (s := Ioc 0 (c * T)) measurableSet_Ioc hf (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc),
    setLIntegral_smul_measure, smul_eq_mul, preimage_const_mul_Ioc₀ _ _ hc, zero_div,
    mul_div_cancel_left₀ T hc.ne'] at h
  exact h.symm

/-- For the exact translated anisotropic center, the widened relative heat
convolution at moving centers over a short time is bounded by the printed
Kato quantity at a fixed center. The multiplier can come from a
derivative-kernel Gaussian majorant. -/
theorem mehlerCenter_short_time_kato_bound {w : KatoPlane → ℝ} (hw : Measurable w)
    {ωx ωy c T : ℝ} (hx : 0 ≤ ωx) (hy : 0 ≤ ωy) (hc : 0 < c) (hT : T ≤ 1)
    (a : KatoPlane) :
    (∫⁻ t in Ioc 0 T, pairHeatAverage w (c * t) (mehlerCenter ωx ωy t a)) ≤
      ENNReal.ofReal (2 * Real.exp (((ωx * a.1) ^ 2 + (ωy * a.2) ^ 2) / (4 * c))) *
        (ENNReal.ofReal (2 * c)⁻¹ * planarKato w (2 * c * T)) := by
  let B := ENNReal.ofReal (2 * Real.exp (((ωx * a.1) ^ 2 + (ωy * a.2) ^ 2) / (4 * c)))
  have hkc : 0 < 2 * c := by positivity
  have hmeas : Measurable (fun t => pairHeatAverage w t a) := measurable_pairHeatAverage hw a
  calc
    _ ≤ ∫⁻ t in Ioc 0 T, B * pairHeatAverage w ((2 * c) * t) a := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      unfold pairHeatAverage
      rw [← lintegral_const_mul B (by unfold relativeHeat; fun_prop)]
      refine lintegral_mono fun z => ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (relativeHeat_mehlerCenter_le hx hy ht.1 (ht.2.trans hT) hc a z) _
    _ = B * (ENNReal.ofReal (2 * c)⁻¹ * ∫⁻ s in Ioc 0 (2 * c * T), pairHeatAverage w s a) := by
      have hm : Measurable (fun t => pairHeatAverage w (2 * c * t) a) :=
        hmeas.comp (measurable_const_mul (2 * c))
      rw [lintegral_const_mul B hm, setLIntegral_time_dilation hmeas hkc]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply mul_le_mul_right
      exact le_iSup (fun b => ∫⁻ s in Ioc 0 (2 * c * T), pairHeatAverage w s b) a

end C187.PassB
