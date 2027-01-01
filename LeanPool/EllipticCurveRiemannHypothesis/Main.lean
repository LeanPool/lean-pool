/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.EllipticCurveModularity
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Main

/-!
# Zeros of L-functions of elliptic curves over the rational numbers

`EllipticRank.arithmetic` constrains every completed L-function of an elliptic curve over `ℚ`.
Modularity supplies such a completion, so its conclusions hold for the actual Hasse–Weil
L-function of every curve.
-/

public section

namespace OAI.NumberTheory.EllipticRank
open OAI.NumberTheory.RankCircuits

/-- Every elliptic curve over `ℚ` has a completed L-function, and all of its zeros lie on the
line `Re s = 1`. -/
theorem riemann_hypothesis (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    ∃ L Λ : ℂ → ℂ, HW.IsCompletion E L Λ ∧ ∀ s : ℂ, Λ s = 0 → s.re = 1 := by
  obtain ⟨L, Λ, h⟩ := completion_exists E hE
  exact ⟨L, Λ, h, (arithmetic E hE).2.1 L Λ h⟩

/-- The entire continuation of the Hasse–Weil L-function of an elliptic curve over `ℚ` has a
finite order of vanishing at `s = 1`, and that order is at least the Mordell–Weil rank. -/
theorem pointRank_le_analyticOrder (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    ∃ L : ℂ → ℂ, HW.IsLFunction E L ∧
      ∃ a : ℕ, analyticOrderAt L 1 = a ∧ HW.pointRank E ≤ a := by
  obtain ⟨L, _, h⟩ := completion_exists E hE
  exact ⟨L, h.1, (arithmetic E hE).1 L h.1⟩

end OAI.NumberTheory.EllipticRank
