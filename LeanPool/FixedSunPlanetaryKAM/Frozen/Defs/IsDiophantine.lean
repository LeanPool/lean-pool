/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Frozen definition `KAM.IsDiophantine`

KAM-dev recorded this statement on 2026-10-27 (statement draft v0.2). KAM-dev cites HL19 (3.1)
and Pos01 (1).
-/

@[expose] public noncomputable section

namespace KAM

/-- `ω ∈ ℝⁿ` is `(γ, τ)`-Diophantine: `γ / |k|₁ ^ τ ≤ |k · ω|` for every nonzero `k ∈ ℤⁿ`
(HL19 (3.1); Pos01 (1)). -/
def IsDiophantine {n : ℕ} (γ τ : ℝ) (ω : Fin n → ℝ) : Prop :=
  ∀ k : Fin n → ℤ, k ≠ 0 → γ / (∑ i, |(k i : ℝ)|) ^ τ ≤ |∑ i, (k i : ℝ) * ω i|

end KAM

end
