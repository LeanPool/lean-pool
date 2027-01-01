/-
Copyright (c) 2026 Jukka Suomela. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jukka Suomela
-/
module

public import LeanPool.TwoColoringOneRound.LowerBound.Defs

public import LeanPool.TwoColoringOneRound.LowerBound.N1000000Data
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Finset

/-!
# LeanPool.TwoColoringOneRound.LowerBound.N1000000AvailFrom
-/

@[expose] public section

namespace Distributed2Coloring.LowerBound

namespace N1000000AvailFrom

open Distributed2Coloring.LowerBound.N1000000Data

/-- Imported auxiliary declaration for the 2-coloring one-round formalization. -/
abbrev n : Nat := N1000000Data.n
/-- Imported auxiliary declaration for the 2-coloring one-round formalization. -/
abbrev SymN := Sym n

/-- Symbols `≥ s` inside `Fin n`. -/
@[implicit_reducible]
def AvailFrom (s : Nat) : Type :=
  { x : SymN // s ≤ x.val }

noncomputable instance (s : Nat) : Fintype (AvailFrom (s := s)) := by
  dsimp [AvailFrom]
  infer_instance

theorem card_availFrom (s : Nat) : Fintype.card (AvailFrom (s := s)) = n - s := by
  classical
  let e : Fin (n - s) ≃ AvailFrom (s := s) :=
    { toFun := fun i =>
        let xVal : Nat := s + i.val
        have hx : xVal < n := by
          have hi : i.val < n - s := i.isLt
          simpa [xVal, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
            (Nat.add_lt_of_lt_sub hi)
        ⟨⟨xVal, hx⟩, Nat.le_add_right _ _⟩
      invFun := fun x =>
        ⟨x.val.val - s, by
          have hxlt : x.val.val < n := x.val.isLt
          have : x.val.val - s < n - s := Nat.sub_lt_sub_right x.property hxlt
          simpa using this⟩
      left_inv := by
        intro i
        simp_all
      right_inv := by
        intro x
        apply Subtype.ext
        apply Fin.ext
        dsimp
        exact Nat.add_sub_of_le x.property }
  simpa using (Fintype.card_congr e).symm

end N1000000AvailFrom

end Distributed2Coloring.LowerBound
