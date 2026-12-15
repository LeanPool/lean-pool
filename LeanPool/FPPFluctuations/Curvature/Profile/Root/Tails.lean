/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Stretched-exponential tail comparisons and summation over doubling steps. -/

public section

namespace FPPCurvature

open MeasureTheory Set
open scoped ENNReal

theorem profileRoot_tail_weaken {c d C D θ ψ b : ℝ} (hc : 0 ≤ c) (hd : c ≤ d)
    (hCD : D ≤ C) (hD : 0 ≤ D) (hθ : θ ≤ ψ) (hb : 1 ≤ b) :
    ENNReal.ofReal (D * Real.exp (-(d * b ^ ψ))) ≤ ENNReal.ofReal (C * Real.exp (-(c * b ^ θ))) :=
      by
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-(d * b ^ ψ)) ≤ Real.exp (-(c * b ^ θ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul hd (Real.rpow_le_rpow_of_exponent_le hb hθ)
      (Real.rpow_nonneg (by linarith) _) (hc.trans hd)))
  exact (mul_le_mul_of_nonneg_left he hD).trans
    (mul_le_mul_of_nonneg_right hCD (Real.exp_nonneg _))

/-- Scaling the level by a fixed factor rescales the exponent's coefficient. -/
theorem profileRoot_tail_scale {R b θ c : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b) :
    Real.exp (-(c * (R * b) ^ θ)) = Real.exp (-((c * R ^ θ) * b ^ θ)) := by
  rw [Real.mul_rpow hR hb, mul_assoc]

/-- A geometric increase of the threshold yields a summable envelope in the step index. -/
theorem profileRoot_measure_geometric_union {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {C c θ lam : ℝ} (hC : 0 < C) (hc : 0 < c) (hθ : 0 < θ) (hlam : 1 < lam) :
    ∃ D : ℝ, 0 < D ∧ ∀ b : ℝ, 1 ≤ b → ∀ E : ℕ → Set Ω,
      (∀ j, P (E j) ≤ ENNReal.ofReal (C * Real.exp (-(c * (b * lam ^ j) ^ θ)))) →
      P (⋃ j, E j) ≤ ENNReal.ofReal (D * Real.exp (-(c * b ^ θ))) := by
  let q := lam ^ θ
  have hq : 1 < q := Real.one_lt_rpow hlam hθ
  let f (n : ℕ) := Real.exp ((-(c * (q - 1))) * n)
  have hsum : Summable f := by
    simpa only [f, mul_comm (-(c * (q - 1)))] using
      Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (mul_pos hc (sub_pos.mpr hq)))
  have hf (n : ℕ) : 0 ≤ f n := Real.exp_nonneg _
  have hmass : 0 < ∑' n, f n :=
    (Real.exp_pos _).trans_le (hsum.le_tsum 0 fun n _ => hf n)
  refine ⟨C * (∑' n, f n), mul_pos hC hmass, fun b hb E hE => ?_⟩
  let B := b ^ θ
  have hB : 1 ≤ B := Real.one_le_rpow hb hθ.le
  have hqpow (n : ℕ) : 1 + (q - 1) * n ≤ q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith only [mul_le_mul_of_nonneg_right ih (zero_lt_one.trans hq).le,
        mul_nonneg (sq_nonneg (q - 1)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have he (n : ℕ) : Real.exp (-(c * (b * lam ^ n) ^ θ)) ≤ Real.exp (-(c * B)) * f n := by
    have hh : (b * lam ^ n) ^ θ = B * q ^ n := by
      rw [Real.mul_rpow (by linarith) (pow_nonneg (by linarith) _),
        ← Real.rpow_natCast_mul (by linarith : 0 ≤ lam), ← Real.rpow_mul_natCast (by linarith : 0 ≤
          lam),
        mul_comm (n : ℝ)]
    rw [hh, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hqpow n) (show 0 ≤ c * B by positivity)
    have h' := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hq.le))
      (mul_nonneg (sub_nonneg.mpr hB) (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
    nlinarith only [h, h']
  let k := C * Real.exp (-(c * B))
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    _ ≤ ∑' j, P (E j) := measure_iUnion_le _
    _ ≤ ∑' j, ENNReal.ofReal (k * f j) := tsum_le_tsum fun n =>
      (hE n).trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [k]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (he n) hC.le))
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hk (hf _)) (hsum.mul_left k),
        tsum_mul_left]
      congr 1
      dsimp [k, B]
      ring

end FPPCurvature
