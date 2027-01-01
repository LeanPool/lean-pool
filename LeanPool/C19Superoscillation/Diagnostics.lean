/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Superoscillation.Intensity

/-! C19 superoscillation: Diagnostics estimates. -/

@[expose] public section

open Complex C19Wigner C19SpeedLimit Filter
open scoped Topology

namespace Superoscillation
noncomputable section

/-- The positive slow-time interval includes any prescribed number of
completed updates when the grid is sufficiently fine. -/
theorem lifetime_resolves_ticks {h T : ℝ} (hh : 0 < h) (hT : 0 < T) (m : ℕ) :
    ∃ B : ℕ, ∀ (L : ℕ) [NeZero L], B ≤ L → m ≤ atTick h (gridSpacing L) T := by
  have hz : Tendsto gridSpacing atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlim : Tendsto (fun L : ℕ => (m : ℝ) * h * gridSpacing L ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (m : ℝ) * h)).mul (hz.pow 2)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hT))
  refine ⟨B, fun L _ hL => ?_⟩
  have hp := mul_pos hh (pow_pos (gridSpacing_pos L) 2)
  unfold atTick
  apply (Nat.le_floor_iff (div_nonneg hT.le hp.le)).2
  apply (le_div_iff₀ hp).2
  rw [← mul_assoc]
  exact (hB L hL).le

/-- The target alternates sign at consecutive half cycles. This makes
resolved short ripples testable by the real part of the recovered phase. -/
theorem target_half_cycle (k : ℕ) :
    unitPhase (2 * ((k : ℝ) * (Real.pi / 2))) = (-1 : ℂ)^k := by
  unfold unitPhase
  have he : (I : ℂ) * ((2 * ((k : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) =
      (k : ℂ) * ((Real.pi : ℂ) * I) := by push_cast; ring
  rw [he, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

/-- In particular the lifetime theorem certifies alternating signs over
as many half cycles as fit in the prescribed detector window. -/
theorem resolved_fringe_sign {L N : ℕ} [NeZero L] {h : ℝ} (n : ℕ) (j : Fin 2)
    (k : ℕ) {η : ℝ} (hη : η < 1)
    (he : ‖observation L N h n j ((k : ℝ) * (Real.pi / 2)) -
      unitPhase (2 * ((k : ℝ) * (Real.pi / 2)))‖ ≤ η) :
    0 < ((-1 : ℂ)^k).re * (observation L N h n j ((k : ℝ) * (Real.pi / 2))).re := by
  let a := observation L N h n j ((k : ℝ) * (Real.pi / 2))
  change ‖a - _‖ ≤ η at he
  rw [target_half_cycle] at he
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow]
    have hb := (Complex.abs_re_le_norm (a - 1)).trans (by simpa [hk.neg_one_pow] using he)
    rw [sub_re, one_re] at hb
    have hc := (abs_le.mp hb).1
    change 0 < 1 * a.re
    linarith
  · rw [hk.neg_one_pow]
    have hb := (Complex.abs_re_le_norm (a - (-1))).trans (by simpa [hk.neg_one_pow] using he)
    rw [sub_re, neg_re, one_re] at hb
    have hc := (abs_le.mp hb).2
    change 0 < (-1) * a.re
    linarith

end
end Superoscillation
