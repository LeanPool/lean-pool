/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Coords
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.USize

/-! # Horizontal unary register

We prescribe tagged shapes to pin down `W.unary` literally;
it won't depend on the elliptic curve.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- The plain one-block shape of size `usize w`. -/
@[instance_reducible] def Mold.unary (w : ℝ) : Mold :=
  .plain 1 (usize w)

theorem Mold.fits_usize (w : ℝ) : Mold.Fits 1 (usize w) := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  use n
  filter_upwards with D
  rcases le_total w 0 with h|h
  · rw [usize_of_nonpos h]; exact Nat.zero_le _
  rw [pow_one]
  exact_mod_cast (usize_le h D).trans (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _))

@[simp] theorem Mold.grade_unary (w : ℝ) : (Mold.unary w).grade = 1 := rfl

namespace Coh
variable (W : Coh) [W.Coords]

/-- The literal object of the unary shape of width `w`, tagged by `t`. -/
def unary (t w : ℝ) : W.C.Ob := (W.lit.obj (.unary w)).tag t

end Coh
end OAI.NumberTheory.BSD.RADCOM
