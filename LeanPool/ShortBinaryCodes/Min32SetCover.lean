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

public import LeanPool.ShortBinaryCodes.Min32SetRows0
public import LeanPool.ShortBinaryCodes.Min32SetRows1
public import LeanPool.ShortBinaryCodes.Min32SetRows2
public import LeanPool.ShortBinaryCodes.Min32SetRows3
public import LeanPool.ShortBinaryCodes.Min32RankAll
import Mathlib.Tactic.FinCases

/-! All five-dimensional seeds and the attainable rank frontier. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

open Seeds

open scoped Classical in
theorem five_seeds (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10) :
    HasRanks C 5 2 ∧
    (if zeros C = 0 then HasRanks C 5 1 else HasRanks C 5 3) := by
  obtain ⟨j,q⟩ := rep_covers C hw hk
  rw [q.zeros,(rep_spec j).2.2.2]
  fin_cases j
  · exact ⟨realize seedJ0R2 q.symm,realize seedJ0R1 q.symm⟩
  · exact ⟨realize seedJ1R2 q.symm,realize seedJ1R3 q.symm⟩
  · exact ⟨realize seedJ2R2 q.symm,realize seedJ2R1 q.symm⟩
  · exact ⟨realize seedJ3R2 q.symm,realize seedJ3R3 q.symm⟩

open scoped Classical in
/-- Each permitted pair is obtained from a boundary subcode by restriction. -/
theorem attain (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10)
    (k r : ℕ) (ke : k ≤ 10) (re : r ≤ k)
    (five : k = 5 → zeros C = 1 → r ≠ 1) (six : k = 6 → 4 + zeros C ≤ r)
    (seven : k = 7 → 6 + zeros C ≤ r) (eight : 8 ≤ k → r = k) :
    HasRanks C k r := by
  by_cases e : r = k
  · have a : HasRanks C 10 10 := (exact_high C hw hk 10 le_rfl (by omega)).2
    exact descend a k r (by omega) re (by omega)
  by_cases a : r = 0
  · subst r
    exact (exact_small C hw hk k (by omega)).2
  obtain ⟨s,f⟩ := five_seeds C hw hk
  obtain ⟨s₆,s₇,_⟩ := rank_profile C hw hk
  by_cases z : zeros C = 0
  · rw [ite_eq_left z] at f s₆ s₇
    have splits : (r ≤ 6 ∧ k ≤ r + 1) ∨ (r ≤ 4 ∧ k ≤ r + 2) ∨
        (r ≤ 2 ∧ k ≤ r + 3) ∨ (r ≤ 1 ∧ k ≤ r + 4) := by omega
    rcases splits with p|p|p|p
    · exact descend (show HasRanks C 7 6 from s₇.2) k r p.1 re (by omega)
    · exact descend (show HasRanks C 6 4 from s₆.2) k r p.1 re (by omega)
    · exact descend s k r p.1 re (by omega)
    · exact descend f k r p.1 re (by omega)
  · rw [ite_eq_right z] at f s₆
    have := zeros_le_one _ hw hk
    have splits : (r ≤ 5 ∧ k ≤ r + 1) ∨ (r ≤ 3 ∧ k ≤ r + 2) ∨
        (r ≤ 2 ∧ k ≤ r + 3) := by omega
    rcases splits with p|p|p
    · exact descend (show HasRanks C 6 5 from s₆.2) k r p.1 re (by omega)
    · exact descend f k r p.1 re (by omega)
    · exact descend s k r p.1 re (by omega)

end
end LeanPool.ShortBinaryCodes.General.Min32
