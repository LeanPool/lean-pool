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

public import LeanPool.ShortBinaryCodes.Min32SetMoment
public import LeanPool.ShortBinaryCodes.Min32RankBounds

/-! The missing rank in dimension five with a zero column. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

open LowDual

open scoped Classical in
/-- The exceptional rank cannot occur with a zero coordinate.
This requires no ten-dimensional parent and no classification. -/
theorem five_hole (D : Space 32) (hw : Allowed D) (hm : 0 < mult D 0)
    (hd : Module.finrank B D = 5) : lowRank D ≠ 1 := by
  let H := Submodule.span B {w | w ∈ D ∧ wt w = 12}
  have h : H ≤ D := Submodule.span_le.mpr fun _ hx => hx.1
  intro h1
  change Module.finrank B H = 1 at h1
  have wide (x : H) (hx : x ≠ 0) : (32:ℤ) - 2 * wt x.val ≤ 8 := by
    have := allowed_sub h hw x hx
    omega
  have unit (f : Form D) : mult D f ≤ 1 := by
    have v := low_multiplicity D H h (all_light D H hw le_rfl) 8 (by decide) wide f
    rw [hd,h1] at v
    norm_num at v
    omega
  have empty : H = ⊥ := by
    apply Submodule.span_eq_bot.mpr
    rintro x ⟨hx,wx⟩
    have ne : x ≠ 0 := by
      rintro rfl
      simp [wt] at wx
    have q : 2 * wt x = 32 := distinct_all_half D (by rw [hd]; decide) unit
      ⟨x,hx⟩ (fun t => ne (congrArg Subtype.val t))
    exfalso
    omega
  rw [empty,finrank_bot] at h1
  exact Nat.zero_ne_one h1

end
end LeanPool.ShortBinaryCodes.General.Min32
