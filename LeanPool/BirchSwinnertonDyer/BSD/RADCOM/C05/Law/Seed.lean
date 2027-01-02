/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Launched
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Probe.Defs

/-! # Seeded launches -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open C05 Energy

variable {R : ℕ} (O : Orchard (launchDims R))

/-- The lane forms in either block are permutation slopes, with the very
same permutation. -/
def PermSlope (π : O.Lane → Equiv.Perm (Fin R)) : Prop :=
  ∀ a i x y,
    (Form.sq (launchDims R) i (Sum.elim x y)).dot (O.g a) =
      PermCharge.slope (π a) x y

/-- Some permutation with the slope property is launched in `C` with parameters `K`, `γ`, `n`, `τ`.
-/
def Seeded (C : Sheet) [C.Length] [C.Complete] (K γ : ℝ) (n : ℕ) (τ : ℝ) : Prop :=
  ∃ π, O.PermSlope π ∧ O.Launched C π K γ n τ

end OAI.NumberTheory.BSD.RADCOM.Orchard
