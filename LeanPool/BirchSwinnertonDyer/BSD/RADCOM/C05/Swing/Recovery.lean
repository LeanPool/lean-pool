/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Path
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Band

/-! # Recovery of terms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Band

open OAI.NumberTheory.HeckeWeil.AR Energy

variable {B : Blocks} {v : Dims B} {O : Orchard v} (S : O.Band)

/-- Good recovery of cuts in `s`, by terms via `f`, at tolerance `ε`. -/
structure Recovers (P : O.Path) (s : Set S.L) (ε : ℝ) (f : S.L → O.Term) : Prop where
  mono : Monotone f
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤
  named (x) : P.Named (f x)
  rank {x} : x ∈ s → |P.r (f x) - len x| < ε
  degree {x} : x ∈ s → ‖P.d (f x) - S.h.deg x‖ < ε
  intermediate {x y} : x ∈ s → y ∈ s → x ≤ y →
    ∀ {V}, P.Named V → f x ≤ V → V ≤ f y →
      ∃ z, x ≤ z ∧ z ≤ y ∧ S.h.Reg z ∧
        |P.r V - len z| < ε ∧ P.d V ≤ S.h.deg z + ε • (1 : Form v)

/-- Arbitrarily accurate recovery is possible along this path. -/
def Recovery (P : O.Path) : Prop :=
  ∀ s : Set S.L, s.Finite → (∀ x ∈ s, S.h.Reg x) →
    ∀ ε : ℝ, 0 < ε → ∃ f, S.Recovers P s ε f

end OAI.NumberTheory.BSD.RADCOM.Orchard.Band
