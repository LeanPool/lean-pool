/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform tails for a dyadic sequence of arrangement tests. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace FPPCurvature

/-- A stretched exponential eventually absorbs any power. -/
theorem cxFreq_eventually_exp_le_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (b : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-c * x ^ p) ≤ x ^ (-b) := by
  have he := ((isLittleO_exp_neg_mul_rpow_atTop hc (-b / p)).bound
    (show (0 : ℝ) < 1 from zero_lt_one))
  filter_upwards [(tendsto_rpow_atTop hp).eventually he, eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  have hx' : Real.exp (-c * x ^ p) ≤ (x ^ p) ^ (-b / p) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hx₀ _) _), one_mul] using hx
  rwa [← Real.rpow_mul hx₀, mul_comm p, div_mul_cancel₀ _ hp.ne'] at hx'

private theorem cxFreq_exp_le_inv_pow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) {b : ℕ} (hb : 0 ≤
  (b : ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-c * x ^ p) ≤ B * x ^ (-(b : ℝ)) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (cxFreq_eventually_exp_le_rpow hc hp b)
  let A := max 1 M
  have hA : 1 ≤ A := le_max_left ..
  refine ⟨A ^ b, by positivity, fun x hx => ?_⟩
  have hB : 1 ≤ A ^ b := one_le_pow₀ hA
  by_cases h : A ≤ x
  · exact (hM x ((le_max_right _ _).trans h)).trans
      (le_mul_of_one_le_left (by positivity) hB)
  · have hxp : 0 < x := zero_lt_one.trans_le hx
    have hmul := Real.rpow_le_rpow_of_nonpos hxp (le_of_not_ge h)
      (neg_nonpos.mpr hb)
    calc
      _ ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.rpow_nonneg hxp.le _))
      _ = A ^ b * A ^ (-(b : ℝ)) := by
        rw [← Real.rpow_natCast A b]
        rw [← Real.rpow_add (zero_lt_one.trans_le hA)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Summing the arrangement bounds over dyadic distances preserves a stretched exponential tail. -/
theorem cxFreq_dyadic_union_tail {c κ α : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hα : 0 < α) (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
      (E : ℕ → Set Ω) (C z : ℝ), 0 ≤ C → 1 ≤ z →
      (∀ d : ℕ, Q (E d) ≤ ENNReal.ofReal
        (C * ((2 : ℝ) ^ d) ^ a * Real.exp (-c * (z * ((2 : ℝ) ^ d) ^ α) ^ κ))) →
      Q (⋃ d, E d) ≤ ENNReal.ofReal (B * C * Real.exp (-(c / 2) * z ^ κ)) := by
  have hc' : 0 < c / 2 := half_pos hc
  obtain ⟨A, hA, hpoly⟩ := cxFreq_exp_le_inv_pow hc' (mul_pos hα hκ) (b := a + 1) (Nat.cast_nonneg
    _)
  refine ⟨2 * A, by positivity, fun {_} [_] Q E C z hC hz hE => ?_⟩
  let K := A * C * Real.exp (-(c / 2) * z ^ κ)
  have hK : 0 ≤ K := by positivity
  have bound (d : ℕ) : Q (E d) ≤ ENNReal.ofReal K * (1 / 2 : ℝ≥0∞) ^ d := by
    let x := (2 : ℝ) ^ d
    have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
    have hzp : 1 ≤ z ^ κ := Real.one_le_rpow hz hκ.le
    have hxp : 1 ≤ x ^ (α * κ) := Real.one_le_rpow hx (mul_nonneg hα.le hκ.le)
    have htail : Real.exp (-c * (z * x ^ α) ^ κ) ≤
        Real.exp (-(c / 2) * z ^ κ) * Real.exp (-(c / 2) * x ^ (α * κ)) := by
      rw [← Real.exp_add, Real.exp_le_exp, Real.mul_rpow (by linarith) (by positivity),
        ← Real.rpow_mul (by positivity)]
      nlinarith only [hc, mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hzp))
        (sub_nonneg.mpr hxp), mul_nonneg hc.le (sub_nonneg.mpr hzp),
        mul_nonneg hc.le (sub_nonneg.mpr hxp)]
    refine (hE d).trans ?_
    have heq : ENNReal.ofReal K * (1 / 2 : ℝ≥0∞) ^ d =
        ENNReal.ofReal (K * (1 / 2 : ℝ) ^ d) := by
      rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow (by norm_num)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [heq]
    apply ENNReal.ofReal_le_ofReal
    change C * x ^ a * _ ≤ _
    calc
      _ ≤ C * x ^ a * (Real.exp (-(c / 2) * z ^ κ) *
          (A * x ^ (-((a + 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (htail.trans (mul_le_mul_of_nonneg_left (hpoly x hx)
          (Real.exp_nonneg _))) (by positivity)
      _ = _ := by
        have hxpos : 0 < x := zero_lt_one.trans_le hx
        rw [div_pow, one_pow, one_div]
        change C * x ^ a * (_ * (A * x ^ (-((a + 1 : ℕ) : ℝ)))) = K * x⁻¹
        rw [← Real.rpow_natCast x a, (Real.rpow_neg_one x).symm]
        calc
          _ = K * (x ^ (a : ℝ) * x ^ (-((a + 1 : ℕ) : ℝ))) := by dsimp [K]; ring
          _ = _ := by
            rw [← Real.rpow_add hxpos]
            push_cast
            congr 2
            ring_nf
  refine (measure_iUnion_le E).trans ((tsum_le_tsum bound).trans ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  norm_num
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul hK]
  apply le_of_eq
  congr 1
  dsimp only [K]
  ring_nf

end FPPCurvature
