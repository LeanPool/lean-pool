/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Kit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Unary

/-! The common beta. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit

variable (s : Kit)

/-- The beta value equal to `1 / a`. -/
def beta : Beta where
  val := (s.a : ℝ)⁻¹
  pos := inv_pos.mpr (by exact_mod_cast s.pos)
  le := inv_le_one_of_one_le₀ (by exact_mod_cast s.pos)

theorem beta_val : (s.beta : ℝ) = (s.a : ℝ)⁻¹ := rfl

theorem inv_beta : (s.beta : ℝ)⁻¹ = s.a := inv_inv _

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
