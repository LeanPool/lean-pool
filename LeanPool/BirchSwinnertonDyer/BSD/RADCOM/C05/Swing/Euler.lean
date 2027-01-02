/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Orchard
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Q

/-! # Euler form of an orchard -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy

variable {B : Blocks} {v : Dims B} (O : Orchard v)

/-- The weighted sum over lanes of the quadratic Euler forms of the lane forms. -/
def euler : Euler v := ∑ a, O.w a • (O.g a).Q (O.g a)

lemma euler_apply (X Y : Form v) :
    O.euler X Y = ∑ a, O.w a * (O.g a).Q (O.g a) X Y := by
  simp only [euler, sum_apply, smul_apply, smul_eq_mul]

lemma euler_symm : Euler.IsSymm O.euler := by
  intro X Y
  rw [euler_apply, euler_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg _ ((O.g a).Q_symm (O.g a) X Y)

end OAI.NumberTheory.BSD.RADCOM.Orchard
