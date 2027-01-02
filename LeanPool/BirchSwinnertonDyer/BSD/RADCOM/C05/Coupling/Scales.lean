/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length

/-! # Scaled objects and their ranks -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- Objects at every nonnegative real rank. -/
def Scales (C : Sheet) [C.Length] : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ X : C.Ob, X.rk = r

/-- A chosen scale object (for use assuming `Scales C`). -/
def scaleObj (C : Sheet) [C.Length] (r : ℝ) : C.Ob :=
  Classical.epsilon fun X => X.rk = r

theorem Scales.rk_scaleObj {C : Sheet} [C.Length] (h : Scales C) {r} (hr : 0 ≤ r) :
    (scaleObj C r).rk = r :=
  Classical.epsilon_spec (h r hr)

end OAI.NumberTheory.BSD.RADCOM.C05
