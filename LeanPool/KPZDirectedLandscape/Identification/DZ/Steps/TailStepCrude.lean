/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary localization estimates for DZ Lemma 3.10

Real-variable inequalities used to localize the maximizers in the interpolation (23):
* `tailStep_chain3_le`: a three-step chain `x → z → w → y` with linear horizon growth `α|x| + Λ`
  and crude shape errors `ρ (136 + 16 u)` on each step is below the reference value
  `-y² - ρ (272 + 64|y|)` once `|x| + |z| + |w|` exceeds `tailStepRadius α Λ ρ y`, and is
  bounded above by `tailStepTop α Λ ρ y` everywhere;
* `tailStep_quad_split`: the parabola identity
  `(z - w)²/d + (w - y)²/e = (z - y)²/(d + e) + (w - w₀)² (d + e)/(d e)`;
* `tailStep_le_of_sq_le`: `D² ≤ X + A D` with `D, A, X ≥ 0` gives `D ≤ A + 1 + X`.
-/

public section

namespace KPZIdentification.DZ

/-- The crude per-step error `136 + 16 u`. -/
@[expose] def tailStepKappa (u : ℝ) : ℝ := 136 + 16 * u

/-- The localization radius of the three-step chain. -/
@[expose] noncomputable def tailStepRadius (α Λ ρ y : ℝ) : ℝ :=
  42 * ((α + 32 * ρ) + (Λ + 2 * y ^ 2 + ρ * (680 + 80 * |y|))) + 1

/-- The global upper bound of the three-step chain. -/
@[expose] noncomputable def tailStepTop (α Λ ρ y : ℝ) : ℝ :=
  11 * (α + 32 * ρ) ^ 2 + Λ + y ^ 2 + ρ * (408 + 16 * |y|)

/-- The reference value `-y² - 2ρ κ(2|y|)`. -/
@[expose] noncomputable def tailStepRef (ρ y : ℝ) : ℝ := -y ^ 2 - ρ * (272 + 64 * |y|)

/-- The three-step chain functional. -/
@[expose] noncomputable def tailStepChain (α Λ ρ y x z w : ℝ) : ℝ :=
  α * |x| + Λ + ρ * (tailStepKappa (|x| + |z|) + tailStepKappa (|z| + |w|) +
    tailStepKappa (|w| + |y|)) - ((x - z) ^ 2 + (z - w) ^ 2 + (w - y) ^ 2)

private theorem tailStep_chain_upper (α Λ ρ y x z w : ℝ) (hα : 0 ≤ α) (hρ : 0 ≤ ρ) :
    tailStepChain α Λ ρ y x z w ≤
      (α + 32 * ρ) * (|x| + |z| + |w|) - (|x| + |z| + |w|) ^ 2 / 42 +
        (Λ + y ^ 2 + ρ * (408 + 16 * |y|)) := by
  have h1 : w ^ 2 ≤ 2 * (w - y) ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (w - y - y)]
  have h2 : z ^ 2 ≤ 2 * (z - w) ^ 2 + 2 * w ^ 2 := by nlinarith [sq_nonneg (z - w - w)]
  have h3 : x ^ 2 ≤ 2 * (x - z) ^ 2 + 2 * z ^ 2 := by nlinarith [sq_nonneg (x - z - z)]
  have hV : (|x| + |z| + |w|) ^ 2 ≤ 3 * (x ^ 2 + z ^ 2 + w ^ 2) := by
    nlinarith [sq_abs x, sq_abs z, sq_abs w, sq_nonneg (|x| - |z|), sq_nonneg (|z| - |w|),
      sq_nonneg (|x| - |w|)]
  have hx := abs_nonneg x
  have hz := abs_nonneg z
  have hw := abs_nonneg w
  have e1 : tailStepChain α Λ ρ y x z w = α * |x| + Λ + (408 * ρ + 16 * (ρ * |x|) +
      32 * (ρ * |z|) + 32 * (ρ * |w|) + 16 * (ρ * |y|)) -
        ((x - z) ^ 2 + (z - w) ^ 2 + (w - y) ^ 2) := by
    unfold tailStepChain tailStepKappa
    ring
  have e2 : (α + 32 * ρ) * (|x| + |z| + |w|) - (|x| + |z| + |w|) ^ 2 / 42 +
      (Λ + y ^ 2 + ρ * (408 + 16 * |y|)) =
      α * |x| + α * |z| + α * |w| + 32 * (ρ * |x|) + 32 * (ρ * |z|) + 32 * (ρ * |w|) +
        Λ + y ^ 2 + 408 * ρ + 16 * (ρ * |y|) - (|x| + |z| + |w|) ^ 2 / 42 := by ring
  have p1 := mul_nonneg hα hz
  have p2 := mul_nonneg hα hw
  have p3 := mul_nonneg hρ hx
  rw [e1, e2]
  linarith [sq_nonneg (x - z), sq_nonneg (z - w)]

/-- Beyond the localization radius the chain is below the reference value. -/
theorem tailStep_chain3_le {α Λ ρ y x z w : ℝ} (hα : 0 ≤ α) (hΛ : 0 ≤ Λ) (hρ : 0 ≤ ρ)
    (hb : tailStepRadius α Λ ρ y < |x| + |z| + |w|) :
    tailStepChain α Λ ρ y x z w ≤ tailStepRef ρ y := by
  have h := tailStep_chain_upper α Λ ρ y x z w hα hρ
  unfold tailStepRadius at hb
  unfold tailStepRef
  set V := |x| + |z| + |w|
  set β := α + 32 * ρ
  set γ := Λ + 2 * y ^ 2 + ρ * (680 + 80 * |y|)
  have hβ : 0 ≤ β := by positivity
  have hγ : 0 ≤ γ := by positivity
  have hV1 : 1 ≤ V := by linarith
  have hVV : V * (42 * (β + γ) + 1) ≤ V * V := mul_le_mul_of_nonneg_left hb.le (by linarith)
  have hγV : γ ≤ γ * V := le_mul_of_one_le_right hγ hV1
  have eγ : γ = (Λ + y ^ 2 + ρ * (408 + 16 * |y|)) + y ^ 2 + ρ * (272 + 64 * |y|) := by ring
  nlinarith

/-- The chain is bounded above. -/
theorem tailStep_chain3_le_top {α Λ ρ y x z w : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) :
    tailStepChain α Λ ρ y x z w ≤ tailStepTop α Λ ρ y := by
  have h := tailStep_chain_upper α Λ ρ y x z w hα hρ
  unfold tailStepTop
  nlinarith [sq_nonneg ((|x| + |z| + |w|) / 42 - (α + 32 * ρ) / 2)]

theorem tailStepRadius_nonneg {α Λ ρ y : ℝ} (hα : 0 ≤ α) (hΛ : 0 ≤ Λ) (hρ : 0 ≤ ρ) :
    1 ≤ tailStepRadius α Λ ρ y := by
  unfold tailStepRadius
  have : 0 ≤ ρ * (680 + 80 * |y|) := by positivity
  nlinarith [sq_nonneg y]

/-- The parabola identity behind the semigroup property of `(x - y)²/t`. -/
theorem tailStep_quad_split {d e : ℝ} (hd : 0 < d) (he : 0 < e) (z w y : ℝ) :
    (z - w) ^ 2 / d + (w - y) ^ 2 / e =
      (z - y) ^ 2 / (d + e) + (w - (z + (y - z) * d / (d + e))) ^ 2 * ((d + e) / (d * e)) := by
  field_simp
  ring

/-- `|z + (y - z) θ| ≤ |z| + |y|` for `θ ∈ [0, 1]`. -/
theorem tailStep_abs_interp_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (z y : ℝ) :
    |z + (y - z) * θ| ≤ |z| + |y| := by
  have : z + (y - z) * θ = (1 - θ) * z + θ * y := by ring
  rw [this]
  calc |(1 - θ) * z + θ * y| ≤ |(1 - θ) * z| + |θ * y| := abs_add_le _ _
    _ = (1 - θ) * |z| + θ * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg h0]
    _ ≤ |z| + |y| := by nlinarith [abs_nonneg z, abs_nonneg y]

/-- `D² ≤ X + A D` with `D, A, X ≥ 0` forces `D ≤ A + 1 + X`. -/
theorem tailStep_le_of_sq_le {D A X : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hX : 0 ≤ X)
    (h : D ^ 2 ≤ X + A * D) : D ≤ A + 1 + X := by
  by_contra hc
  rw [not_le] at hc
  have h1 : 1 ≤ D := by linarith
  have : D * (A + 1 + X) < D * D := mul_lt_mul_of_pos_left hc (by linarith)
  nlinarith

end KPZIdentification.DZ

end
