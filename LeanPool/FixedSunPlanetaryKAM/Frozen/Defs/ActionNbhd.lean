/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Frozen definition `KAM.actionNbhd`

KAM-dev recorded this statement on 2026-10-27 (statement draft v0.2). KAM-dev cites ruling Q5.
-/

@[expose] public noncomputable section

namespace KAM

/-- The complex `r`-neighbourhood `{I ∈ ℂⁿ : dist(I, B) < r}` of a set `B ⊆ ℝⁿ` of actions
(sup norm). -/
def actionNbhd {n : ℕ} (B : Set (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℂ) :=
  {I | ∃ J ∈ B, ‖I - (fun i => (J i : ℂ))‖ < r}

end KAM

end
