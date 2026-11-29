/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.OuterFace.SmallShape.Terminal.Polynomial

/-!
# The three terminal shape boundaries

The fixed shape `6/5`, the lower line `(6x + 3)/13` and the unit shape
carry the terminal comparisons for the small-shape duration test.
-/

@[expose] public section
namespace SmoothedOctagon.LowerRatioTerminal

/-- The expression `Shape` used in the small-shape terminal cases. -/
inductive Shape where
  | fixed
  | line
  | unit

/-- The expression `alpha` used in the small-shape terminal cases. -/
noncomputable def alpha : Shape → List ℝ
  | .fixed => [6 / 5]
  | .line => [3 / 13, 6 / 13]
  | .unit => [1]

/-- The expression `betaSum` used in the small-shape terminal cases. -/
noncomputable def betaSum : Shape → ℝ → List ℝ
  | .fixed, C => [(6 + C) / 5, 1]
  | .line, C => [(3 - 10 * C) / 13, (19 + 6 * C) / 13]
  | .unit, _ => [1, 1]

/-- The expression `leftEnd` used in the small-shape terminal cases. -/
noncomputable def leftEnd : Shape → ℝ
  | .fixed => 3 / 2
  | .line => 5 / 3
  | .unit => 3 / 2

/-- The expression `rightEnd` used in the small-shape terminal cases. -/
noncomputable def rightEnd : Shape → ℝ
  | .fixed | .line => 2
  | .unit => 5 / 3

/-- The quantity `slopeList (numeratorList (alpha k) (betaSum k C) u) (alpha k) (betaSum k C)` in
the small-shape terminal cases. -/
noncomputable def slope (k : Shape) (C u : ℝ) : List ℝ :=
  slopeList (numeratorList (alpha k) (betaSum k C) u) (alpha k) (betaSum k C)

/-- The quantity `curve (numeratorList (alpha k) (betaSum k C) u) (alpha k) (betaSum k C)` in the
small-shape terminal cases. -/
noncomputable def test (k : Shape) (C u : ℝ) : ℝ → ℝ :=
  curve (numeratorList (alpha k) (betaSum k C) u) (alpha k) (betaSum k C)

theorem alpha_pos (k : Shape) {x : ℝ} (hx : 3 / 2 ≤ x) : 0 < polyHorner (alpha k) x := by
  cases k <;> simp only [alpha, polyHorner] <;> linarith

theorem betaSum_pos (k : Shape) {C x : ℝ} (hC : C = 1 / 2 ∨ C = 10 / 13)
    (hx : 3 / 2 ≤ x) : 0 < polyHorner (betaSum k C) x := by
  cases k <;> rcases hC with rfl | rfl <;> norm_num [betaSum, polyHorner] <;> linarith

theorem face_test (k : Shape) {x C u : ℝ} (hC : C = 1 / 2 ∨ C = 10 / 13) (hx : 3 / 2 ≤ x) :
    test k C u x = lroF1 x (polyHorner (alpha k) x)
      (x + C * (polyHorner (alpha k) x - 1)) u := by
  have hA := alpha_pos k hx
  have he : polyHorner (alpha k) x + (x + C * (polyHorner (alpha k) x - 1)) =
      polyHorner (betaSum k C) x := by
    cases k <;> simp only [alpha, betaSum, polyHorner] <;> ring
  rw [face_eq (by linarith) hA (he ▸ betaSum_pos k hC hx), he]
  simp only [test, curve, eval_numeratorList]

end SmoothedOctagon.LowerRatioTerminal
