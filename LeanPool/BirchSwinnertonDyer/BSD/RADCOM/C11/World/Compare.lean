/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.Defs

/-! # Comparison of vertical and horizontal degrees -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {L : Type*} [RankLat L]

/-- For flags `A`, `T`, `H`, some flag `P` achieves `d` value at least the bid from `A` and `H`,
minus distance penalties and `ε`. -/
def Compare (d h : Deg L ℝ) (vis : Set L) (β c : ℝ) : Prop :=
  ∀ {A T H : F L}, d.FinReg A → SimpleOn vis T → h.FinReg H →
  ∀ {t ε : ℝ}, 0 < t → t < 1 → 0 < ε →
  ∃ P : F L, d.FinReg P ∧
    t * d.fd A + t * c + h.fd H - dist H T ^ 2 / (4 * β * t) -
        dist A T ^ 2 / (2 * (1-t)) - ε ≤
      (1+t) * (d.fd P - dist P A ^ 2 / 2)

end OAI.NumberTheory.BSD.RADCOM.Deg
