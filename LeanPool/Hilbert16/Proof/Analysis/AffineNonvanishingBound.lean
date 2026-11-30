/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# An affine function without a nearby root bounds its slope

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.3, lines 217–250;
coord/PROOF_ROUTE.md, Section 2, item 3.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

/-- If an affine scalar never vanishes on a symmetric parameter interval, its slope
is bounded by its intercept divided by the interval radius. The root -a/b proves
this directly, including the zero-slope case. -/
theorem affine_abs_bound {a b δ : ℝ}
    (h : ∀ t : ℝ, |t| < δ → a + t * b ≠ 0) : δ * |b| ≤ |a| := by
  by_cases hb : b = 0
  · simp [hb]
  by_contra hn
  have hsmall : |-(a / b)| < δ := by
    rw [abs_neg, abs_div, div_lt_iff₀ (abs_pos.mpr hb)]
    nlinarith [lt_of_not_ge hn]
  apply h (-(a / b)) hsmall
  field_simp
  ring

end Hilbert16
