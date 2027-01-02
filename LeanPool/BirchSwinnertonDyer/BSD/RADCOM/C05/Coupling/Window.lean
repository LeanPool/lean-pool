/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Cells

/-! Finite window for averaging. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PairData

/-- A nonempty finite set of admissible grades for the paired system `a`. -/
structure Window (a : PairData) where
  /-- The finite set of width matrices forming the window. -/
  F : Finset (HMat ℕ)
  ne : F.Nonempty
  valid : ∀ i ∈ F, a.grade i

namespace Window

variable {a : PairData} (w : a.Window)

/-- The reciprocal of the number of elements of the window. -/
def scale : ℝ := (w.F.card : ℝ)⁻¹

theorem pos : 0 < w.scale := inv_pos.mpr (by exact_mod_cast w.ne.card_pos)

open scoped Classical in
/-- The proportion of window elements `i` for which `i + H` leaves the window. -/
def loss (H : HMat ℕ) : ℝ :=
  (w.F.filter fun i => i + H ∉ w.F).card * w.scale

end Window
end OAI.NumberTheory.BSD.RADCOM.C05.PairData
