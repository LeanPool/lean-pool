/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Scalar exponential comparison on a closed interval

Source: corrected §2.4 Lemma 2.3, the exponential trajectory estimates.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- If `f' ≤ K f`, the integrating factor gives the exponential upper bound.
Source: §2.4, lines 263–265. Multiply by `exp (-K*t)`, whose product derivative
is nonpositive, apply the real mean value theorem, and cancel the positive factor.
No sign assumption on `K` or `f` is needed, and the interval may be a singleton.
DAG: G11B_ScalarExponentialComparison. -/
theorem scalarExponentialComparison {f f' : ℝ → ℝ} {K time : ℝ}
    (htime : 0 ≤ time)
    (hf : ∀ t ∈ Icc 0 time, HasDerivWithinAt f (f' t) (Icc 0 time) t)
    (hbound : ∀ t ∈ Icc 0 time, f' t ≤ K * f t) :
    f time ≤ f 0 * Real.exp (K * time) := by
  let g : ℝ → ℝ := fun t ↦ f t * Real.exp (-K * t)
  have hg (t : ℝ) (ht : t ∈ Icc 0 time) : HasDerivWithinAt g
      ((f' t - K * f t) * Real.exp (-K * t)) (Icc 0 time) t := by
    convert (hf t ht).mul
      (((hasDerivAt_id t).const_mul (-K)).exp.hasDerivWithinAt) using 1 <;>
      first | rfl | (dsimp [g]; ring)
  have hmono : AntitoneOn g (Icc 0 time) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 time)
      (fun t ht ↦ (hg t ht).continuousWithinAt)
      (fun t ht ↦ (hg t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound t (interior_subset ht)))
      (Real.exp_pos _).le
  have h := hmono (show (0 : ℝ) ∈ Icc 0 time from ⟨le_rfl, htime⟩)
    ⟨htime, le_rfl⟩ htime
  dsimp [g] at h
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (K * time)).le
  simpa only [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
    mul_one] using h'

end Hilbert16
