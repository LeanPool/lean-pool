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

public import LeanPool.ShortBinaryCodes.Min32SetCover
public import LeanPool.ShortBinaryCodes.Min32SetHole

/-! All ranks of the span of words of weight twelve in any subcode of each of the four parents. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

open scoped Classical in
/-- Complete attainable sets, with the unique internal hole at k=5 and r=1
for both parents having a zero coordinate. No prior condition on k,r is needed. -/
theorem complete_spectrum (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10)
    (k r : ℕ) :
    HasRanks C k r ↔
      k ≤ 10 ∧ r ≤ k ∧ (k = 5 → zeros C = 1 → r ≠ 1) ∧
      (k = 6 → 4 + zeros C ≤ r) ∧ (k = 7 → 6 + zeros C ≤ r) ∧
      (8 ≤ k → r = k) := by
  constructor
  · rintro ⟨D,h,rfl,rfl⟩
    have z := zeros_le_one C hw hk
    refine ⟨(Submodule.finrank_mono h).trans hk.le, ?_, ?_, ?_, ?_, ?_⟩
    · exact Submodule.finrank_mono (show Submodule.span B {w | w ∈ D ∧ wt w = 12} ≤ D from
        Submodule.span_le.mpr fun _ hx => hx.1)
    · intro h5 h1
      exact five_hole D (allowed_sub h hw) (mult_zero h (by omega)) h5
    · intro h6
      by_cases e : zeros C = 0
      · rw [e,add_zero]
        exact six_floor C D hw h h6
      · have := padded_floor C D hw (by omega) h h6
        omega
    · intro h7
      by_cases e : zeros C = 0
      · rw [e,add_zero]
        exact seven_floor C D hw h h7
      · rw [rank_at D (sufficient C hw hk D h (by omega))]
        omega
    · intro h8
      exact rank_at D (sufficient C hw hk D h (by omega))
  · rintro ⟨a,b,c,d,e,f⟩
    exact attain C hw hk k r a b c d e f

end
end LeanPool.ShortBinaryCodes.General.Min32
