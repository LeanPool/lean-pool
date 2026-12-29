/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Web

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Powers with right bracketing

We include the unit even at positive exponents.
-/

variable {F : Frame} {A : F}

/-- Register power. -/
@[implicit_reducible] def powReg (A : F) : ℕ → F
  | 0 => F.unit
  | n + 1 => A ▣ powReg A n

variable {W : Web F}

/-- Tensor power. -/
def powPt (x : W A) : (n : ℕ) → W (powReg A n)
  | 0 => 0
  | n + 1 => x ⊗ᵍ powPt x n

@[simp] theorem powPt_zero (x : W A) : powPt x 0 = 0 := rfl

theorem powPt_succ (x : W A) (n : ℕ) : powPt x (n + 1) = x ⊗ᵍ powPt x n := rfl

end OAI.NumberTheory.HeckeWeil.G
