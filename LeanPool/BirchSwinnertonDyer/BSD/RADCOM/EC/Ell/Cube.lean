/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Four
import Mathlib.Tactic.LinearCombination

/-! Cube law from the four-wall identity. -/

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

public instance cubeLaw : CubeLaw where
  pic_add_right := by
    intro E A _ _ Y x y z
    have h := Curve.Triple.four_walls x y z
    have h₁ := Curve.Triple.four_walls x y 0
    have h₂ := Curve.Triple.four_walls x z 0
    have h₃ := Curve.Triple.four_walls y z 0
    dsimp only at h h₁ h₂ h₃
    simp only [add_zero, sub_zero, Curve.pic_theta_zero] at h₁ h₂ h₃
    rw [E.pic_poincare, E.pic_poincare, E.pic_poincare, ← add_assoc x]
    linear_combination (norm := abel) h₁ + h₂ + h₃ - h

end OAI.NumberTheory.BSD.RADCOM
