/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Wall

/-!
# Matching sites against a row

Matching means the row takes the site value on the tuple.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG.Space

/-- Use at rows supported in `t`, with axes in `t` all of color `a`. -/
def Matches (E : Curve) (a : Color) (t : Finset ℕ) (v : QRow ℕ)
    (P : (a.curve E).Point KB) (g : ℕ → (a.curve E).Point KB) : Prop :=
  ∃ x : pt KB ⟶ E.world,
    (∀ i ∈ t, x ≫ E.row kbI a color (QMat.unitRow i) = (a.curve E).points KB (g i)) ∧
      x ≫ E.row kbI a color v = (a.curve E).points KB P

end OAI.NumberTheory.BSD.RADCOM.Curve
