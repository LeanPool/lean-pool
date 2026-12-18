/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor.Basic
meta import Mathlib.Tactic.Abel

/-!
The edge estimate is algebraic. In squared-degree coordinates the numerator
is a squared increment. If the smaller increment is `p` and the next is `q`,
the first squared denominator grows by a factor at most `(p+q)/p`, when
`p > 0`. We use its cross-multiplied form, which also handles `p = 0`.
-/

@[expose] public section

noncomputable section
namespace SixthSombor

private def den (t : ℝ) : ℝ := (Real.sqrt 2 + 2 * Real.sqrt t) ^ 2

private theorem den_pos (t : ℝ) : 0 < den t := by
  unfold den
  positivity

private theorem den_mono {s t : ℝ} (h : s ≤ t) : den s ≤ den t := by
  unfold den
  gcongr

private theorem den_step {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p ≤ s) :
    p * den (s + q) ≤ (p + q) * den s := by
  have hs₀ : 0 ≤ s := hp.trans hs
  have hx := Real.sqrt_nonneg s
  have hy := Real.sqrt_nonneg (s + q)
  have he : Real.sqrt (s + q) ^ 2 - Real.sqrt s ^ 2 = q := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hs₀]
    ring
  have hxy : Real.sqrt s ≤ Real.sqrt (s + q) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right hq)
  have h₁ : p * (Real.sqrt (s + q) - Real.sqrt s) ≤ q * Real.sqrt s := by
    calc
      _ ≤ (Real.sqrt s) ^ 2 * (Real.sqrt (s + q) - Real.sqrt s) :=
        mul_le_mul_of_nonneg_right (by rwa [Real.sq_sqrt hs₀]) (sub_nonneg.mpr hxy)
      _ ≤ _ := by
        have hprod := mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hxy)
        nlinarith only [hprod, congrArg (· * Real.sqrt s) he]
  have h₂ : p * q ≤ q * (Real.sqrt s) ^ 2 := by
    rw [Real.sq_sqrt hs₀, mul_comm q]
    exact mul_le_mul_of_nonneg_right hs hq
  unfold den
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg 2),
    h₂, congrArg (p * ·) he, mul_nonneg hq (sq_nonneg (Real.sqrt 2))]

private theorem den_bound {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p ≤ s) :
    p ^ 2 / den s + q ^ 2 / den (s + q + p) ≤ (p + q) ^ 2 / den (s + q) := by
  have hl : p ^ 2 / den s ≤ p * (p + q) / den (s + q) := by
    rw [div_le_div_iff₀ (den_pos _) (den_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left (den_step hp hq hs) hp]
  have hr : q ^ 2 / den (s + q + p) ≤ q ^ 2 / den (s + q) :=
    div_le_div_of_nonneg_left (sq_nonneg q) (den_pos _)
      (den_mono (le_add_of_nonneg_right hp))
  refine (add_le_add hl hr).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hp hq]) (den_pos _).le

private theorem square_sub_swap (x y : ℝ) : (x - y) ^ 2 = (y - x) ^ 2 := by
  rw [← neg_sub y x, neg_sq]

/-- Extending an edge to the maximum degree pays for both subintervals. -/
theorem edge_le {a b D : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) :
    F a b ≤ Q D a - Q D b := by
  have hp : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (by gcongr)
  have h₀ : 0 ≤ b := ha.trans hab
  have hq : 0 ≤ D ^ 2 - b ^ 2 := sub_nonneg.mpr (by gcongr)
  have hs : b ^ 2 - a ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a]
  have h := den_bound hp hq hs
  rw [show a ^ 2 + b ^ 2 + (D ^ 2 - b ^ 2) = a ^ 2 + D ^ 2 by abel,
    show a ^ 2 + D ^ 2 + (b ^ 2 - a ^ 2) = b ^ 2 + D ^ 2 by abel,
    show b ^ 2 - a ^ 2 + (D ^ 2 - b ^ 2) = D ^ 2 - a ^ 2 by abel,
    square_sub_swap (b ^ 2) (a ^ 2), square_sub_swap (D ^ 2) (b ^ 2),
    square_sub_swap (D ^ 2) (a ^ 2)] at h
  rw [le_sub_iff_add_le]
  simpa only [Q, F, div_pow, den] using h

/-- The potential drops strictly as the degree increases. -/
theorem Q_strict {a b D : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ D) :
    Q D b < Q D a := by
  have hsq : a ^ 2 < b ^ 2 := by gcongr
  have hpos : 0 < F a b := by
    unfold F
    exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hsq.ne) (by positivity))
  exact sub_pos.mp (hpos.trans_le (edge_le ha hab.le hb))

end SixthSombor
