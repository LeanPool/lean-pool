/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Common time gap and endpoint motion estimates on the five pieces removed during restoration. -/

public section

namespace FPPCurvature

/-- The two trim intervals and three hole intervals have a common time gap bound. -/
theorem restore_five_short_gaps {h ε q a b : ℝ} (hh : 0 ≤ h) (he : 0 ≤ ε) (hq : 0 ≤ q)
    (hqh : q ≤ h) (ha : -1 / 2 - ε ≤ a ∧ a ≤ -1 / 2) (hb : 1 / 2 ≤ b ∧ b ≤ 1 / 2 + ε) :
    let v := 2 * h + ε
    |(-1 / 2 : ℝ) - a| ≤ v ∧ |0 - (-h)| ≤ v ∧ |q - 0| ≤ v ∧
      |h - q| ≤ v ∧ |b - 1 / 2| ≤ v := by
  intro v
  have h₀ : 0 ≤ v := by dsimp [v]; linarith only [hh, he]
  exact ⟨abs_le.mpr ⟨by linarith only [h₀, ha.2], by dsimp [v]; linarith only [ha.1, hh]⟩,
    abs_le.mpr ⟨by linarith only [h₀, hh], by dsimp [v]; linarith only [hh, he]⟩,
    abs_le.mpr ⟨by linarith only [h₀, hq], by dsimp [v]; linarith only [hqh, hh, he]⟩,
    abs_le.mpr ⟨by linarith only [h₀, hqh], by dsimp [v]; linarith only [hh, hq, he]⟩,
    abs_le.mpr ⟨by linarith only [h₀, hb.1], by dsimp [v]; linarith only [hb.2, hh]⟩⟩

end FPPCurvature
