/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Peer32Swap
public import LeanPool.ShortBinaryCodes.Peer32Cross
public import Mathlib.Logic.Relation

/-! The whole neighbour graph is connected. Within a type, the edges are exactly swaps. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Relation
variable {D E C K : Space 32} {p q : P}

/-- Edges within one permutation class. -/
def Within (D E : Space 32) := Adj D E ∧ Equivalent D E

/-- Edges between the two permutation classes. -/
def Across (D E : Space 32) := Adj D E ∧ ¬ Equivalent D E

theorem Across.flip (h : Across D E) : Across E D :=
  ⟨h.1.flip,fun e => h.2 e.symm⟩

theorem Across.map (h : Across D E) (p : P) : Across (acted D p) (acted E p) :=
  ⟨h.1.map p,not_same_map h.2 p⟩

theorem moves (d : Optimal D) (p : P) :
    ReflTransGen Within D (acted D p) := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one => rw [acted_id]
  | mul_swap p i j h ih =>
    rw [acted_mul]
    exact ih.tail ⟨any_swap (d.transfer (same (act D p))) h,same (act _ _)⟩

theorem within_iff (d : Optimal D) :
    ReflTransGen Within D E ↔ Equivalent D E := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans h.2
  · rintro ⟨p,h⟩
    rw [← fixed (show Carries D E p from h)]
    exact moves d p

theorem same_connected (d : Optimal D) (e : Equivalent D E) :
    ReflTransGen Adj D E := by
  have r := (within_iff d).mpr e
  clear e
  induction r with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h.1

theorem anchored (d : Optimal D) : ReflTransGen Adj D3 D := by
  rcases d.cases with h|h
  · exact same_connected opt3 h.symm
  · exact .head base_cross <| same_connected base_cross.2.1
      ((same (act D5 matchPerm)).symm.trans h.symm)

theorem connected (D E : Space 32) (d : Optimal D) (e : Optimal E) :
    ReflTransGen Adj D E := by
  have h := anchored d
  suffices ReflTransGen Adj D D3 from this.trans (anchored e)
  clear d
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .head step.flip ih

theorem across_start : Across D3 (acted D5 matchPerm) :=
  ⟨base_cross,fun h => inequivalent (h.trans (same (act D5 matchPerm)).symm)⟩

theorem reach_swap (h : ReflTransGen Across D E) :
    ReflTransGen Across E D := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .head step.flip ih

theorem reach_move (h : ReflTransGen Across D E) (p : P) :
    ReflTransGen Across (acted D p) (acted E p) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step.map p)

end
end LeanPool.ShortBinaryCodes.General.Peer32
