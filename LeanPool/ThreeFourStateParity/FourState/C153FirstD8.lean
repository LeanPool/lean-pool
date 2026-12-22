/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153D4
/-! # The first, slow-cancellation term in the printed (D.8) decomposition -/

@[expose] public section

noncomputable section
open scoped lp NNReal

namespace C153.SlowParity

open IntegerSmoothing FastSmoothing

/-- For every integer observation time (n≥2), the exact first contribution
of (D.8) to total variation obeys the printed ((5π/16+15/32)/s) bound.
The second, fast-law defect term is not part of this result. -/
theorem first_D8_term {s : ℝ≥0} (hs : 6 ≤ s) (n : ℕ) (hn : 2 ≤ n) :
    ‖conv (fastLaw s (s ^ 3) (n : ℝ≥0)) (slowLaw (n : ℝ≥0) - oneStepPower n)‖ / 2 ≤
      (5 * Real.pi / 16 + 15 / 32) / (s : ℝ) := by
  let f := fastLaw s (s ^ 3) (n : ℝ≥0)
  let m := Real.pi * n / 2
  let v := Real.pi / 4 + 1 / 8
  let vp := Real.pi * n / 4 + (1 - Real.exp (-2 * (Real.pi * n))) / 8
  let vq := (n : ℝ) * (Real.pi / 4 + (1 - Real.exp (-2 * Real.pi)) / 8)
  let q := (-Real.exp (-Real.pi)) ^ n
  let M (b : Bool) := (1 + (if b then 1 else -1) * q) / 2
  let J (_ : Bool) := Real.pi * n / 4
  have hP : (timePath n).Statistics m vp q 0 := integer_time_statistics n
  have hQ : (repeatedPath n).Statistics m vq q 0 := repeated_statistics n
  have hJ (b : Bool) : (timePath n).Moment (classFirstTest b) (J b) ∧
      (repeatedPath n).Moment (classFirstTest b) (J b) :=
    ⟨(D2_class_cancellation n b).2.2.1, (D2_class_cancellation n b).2.2.2⟩
  have hD4 := PathLaw.parity_smooth_difference (P := timePath n) (Q := repeatedPath n)
    (M := M) (J := J) hP.class_mass (fun b ↦ (hJ b).1) hP.variance_sum
      hQ.class_mass (fun b ↦ (hJ b).2) hQ.variance_sum f
  rw [timePath_mass, repeatedPath_mass, conv_comm] at hD4
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := (by decide : 0 < (2 : ℕ)).trans_le hn
  have hnN : 0 < (n : ℝ≥0) := by exact_mod_cast hn0
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hsr : 0 < (s : ℝ) := by
    exact_mod_cast (show 0 < s from (by norm_num : 0 < (6 : ℝ≥0)).trans_le hs)
  have hfast : ‖diffTwo (diffTwo f)‖ ≤ 5 / ((s : ℝ) * (n : ℝ)) := by
    simpa only [NNReal.coe_natCast] using four_state_fast_smoothing hs hnN
  have hp : vp ≤ v * (n : ℝ) := by
    have he := Real.exp_pos (-2 * (Real.pi * n))
    dsimp only [vp, v]
    nlinarith only [he, hnR]
  have hq : vq ≤ v * (n : ℝ) := by
    have he := mul_nonneg (Real.exp_nonneg (-2 * Real.pi)) (Nat.cast_nonneg (α := ℝ) n)
    dsimp only [vq, v]
    nlinarith only [he]
  have hC : (vp + vq) / 4 + 1 / 4 ≤ v * n / 2 + 1 / 4 := by linarith only [hp, hq]
  have hV : 0 ≤ v * n / 2 + 1 / 4 := by
    unfold v
    have := Real.pi_pos
    positivity
  have hh : (1 : ℝ) / (4 * n) ≤ 1 / 8 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith only [hnR]
  calc
    _ ≤ (((vp + vq) / 4 + 1 / 4) * ‖diffTwo (diffTwo f)‖) / 2 :=
      div_le_div_of_nonneg_right hD4 (by norm_num)
    _ ≤ ((v * n / 2 + 1 / 4) * (5 / ((s : ℝ) * n))) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul hC hfast (norm_nonneg _) hV) (by norm_num)
    _ = (5 / (2 * (s : ℝ))) * (v / 2 + 1 / (4 * n)) := by
      field_simp
    _ ≤ (5 / (2 * (s : ℝ))) * (v / 2 + 1 / 8) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hh) (by positivity)
    _ = _ := by
      dsimp only [v]
      ring

end C153.SlowParity
