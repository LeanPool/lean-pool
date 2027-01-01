/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.BondEstimates

/-! # The cubic remainder in the centered reciprocal onsite work -/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset Stage1Native.SharedAction
noncomputable section

/-- The cubic contribution is bounded on the whole slow-time interval.
    The extra factor h² comes from the three aligned time increments. -/
theorem leading_cubic_work_slow_time (da db du dv : ℕ → Profile CubicSite)
    {h eps K A B T : ℝ} {N : ℕ}
    (hh : 0 < h) (he : 0 < eps) (he₁ : eps ≤ 1) (hK : 0 < K) (hKE : K ≤ eps ^ 2)
    (hA : 0 < A) (hB : 0 ≤ B) (hT : (N : ℝ) * h * eps ^ 2 ≤ T)
    (ha : ∀ n < N, SpatialBound 3 (da n) (h * eps ^ 3 * A))
    (hb : ∀ n < N, ∀ i, ‖db n i‖ ≤ h * eps ^ 4 * B)
    (hu : ∀ n < N, SpatialBound 2 (du n) (h * K))
    (hv : ∀ n < N, SpatialBound 2 (dv n) (h * K)) :
    let work := fun n i => 19 * (((db n i).re + (dv n i).re) * Complex.normSq (du n i) +
      2 * (dv n i).re * realPair (da n i) (du n i))
    (∀ n < N, Summable (fun i => |work n i|)) ∧
      (∑ n ∈ range N, ∑' i, |work n i|) ≤ h ^ 2 * T * ((19 * B + 19 + 38 * A) * K ^ 2) := by
  let work := fun n i => 19 * (((db n i).re + (dv n i).re) * Complex.normSq (du n i) +
    2 * (dv n i).re * realPair (da n i) (du n i))
  let C := 19 * B + 19 + 38 * A
  have hε₃ : eps ^ 3 ≤ eps ^ 2 := by
    rw [show eps ^ 3 = eps ^ 2 * eps by ring]
    exact mul_le_of_le_one_right (sq_nonneg eps) he₁
  have hε₄ : eps ^ 4 ≤ eps ^ 2 := by
    rw [show eps ^ 4 = eps ^ 2 * eps ^ 2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ he.le he₁ 2)
  have hstep (n : ℕ) (hn : n < N) (s : Finset CubicSite) :
      ∑ i ∈ s, |work n i| ≤ h ^ 3 * eps ^ 2 * (C * K ^ 2) := by
    have hpos : 0 < h * K := mul_pos hh hK
    have hv₆ := (hv n hn).sixth_of_sq
    have hp (i : CubicSite) :
        ‖db n i + dv n i‖ ≤ h * eps ^ 4 * B + h * K :=
      (norm_add_le _ _).trans (add_le_add (hb n hn i) ((hv n hn).site_le (by decide) i))
    have hw := finite_onsite_work_bound s (da n) (db n + dv n) (du n) (dv n)
      (show 0 < h * eps ^ 3 * A by positivity) (show 0 ≤ h * eps ^ 4 * B + h * K by positivity)
      hpos hpos (fun i _ => hp i) ((ha n hn).2 s) ((hu n hn).2 s) (hv₆.2 s)
    have heq (i : CubicSite) : work n i =
        19 * ((db n + dv n) i).re * Complex.normSq (du n i) +
          38 * (dv n i).re * realPair (da n i) (du n i) := by
      simp only [work, Pi.add_apply, Complex.add_re]
      ring
    simp only [heq]
    refine hw.trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hε₄ (show 0 ≤ 19 * h ^ 3 * B * K ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hKE (show 0 ≤ 19 * h ^ 3 * K ^ 2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hε₃ (show 0 ≤ 38 * h ^ 3 * A * K ^ 2 by positivity)
    dsimp [C]
    nlinarith only [h₁, h₂, h₃]
  refine ⟨fun n hn => summable_of_sum_le (fun _ => abs_nonneg _) (hstep n hn), ?_⟩
  change (∑ n ∈ range N, ∑' i, |work n i|) ≤ h ^ 2 * T * (C * K ^ 2)
  calc
    _ ≤ ∑ _ ∈ range N, h ^ 3 * eps ^ 2 * (C * K ^ 2) :=
      sum_le_sum fun n hn => Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) (hstep n (mem_range.mp
        hn))
    _ = ((N : ℝ) * h * eps ^ 2) * (h ^ 2 * (C * K ^ 2)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ T * (h ^ 2 * (C * K ^ 2)) := mul_le_mul_of_nonneg_right hT (by dsimp [C]; positivity)
    _ = _ := by ring

end
end C19SchrodingerPoisson
