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

public import LeanPool.ShortBinaryCodes.Min32SetAll

/-! Exact subcode rank spectrum for any optimal length-31 code. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min31
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

open Pad31

open scoped Classical in
/-- Padding preserves the span of each weight separately. -/
theorem padded_level (D : Space 31) (t : ℕ) :
    Submodule.span B {w | w ∈ pad D ∧ wt w = t} =
      pad (Submodule.span B {w | w ∈ D ∧ wt w = t}) := by
  have map (E : Space 31) : pad E = E.map padWord := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  have image : {w | w ∈ pad D ∧ wt w = t} = padWord '' {w | w ∈ D ∧ wt w = t} := by
    ext y
    constructor
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x.val,⟨x.property,(weight_pad _).symm.trans hx⟩,rfl⟩
    · rintro ⟨x,⟨hx,wx⟩,rfl⟩
      exact ⟨⟨⟨x,hx⟩,rfl⟩,(weight_pad _).trans wx⟩
  rw [map (Submodule.span B {w | w ∈ D ∧ wt w = t}),Submodule.map_span,image]

open scoped Classical in
theorem pad_spectrum (C : Space 31) (k r : ℕ) :
    (∃ D : Space 31, D ≤ C ∧ Module.finrank B D = k ∧
      Module.finrank B (Submodule.span B {w | w ∈ D ∧ wt w = 12}) = r) ↔
    Min32.HasRanks (pad C) k r := by
  have eq (D : Space 31) : Min32.lowRank (pad D) =
      Module.finrank B (Submodule.span B {w | w ∈ D ∧ wt w = 12}) := by
    unfold Min32.lowRank
    rw [padded_level]
    exact finrank_pad _
  constructor
  · rintro ⟨D,h,s,a⟩
    refine ⟨pad D,?_,(finrank_pad D).trans s,(eq D).trans a⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,h x.property⟩,rfl⟩
  · rintro ⟨E,p,q,u⟩
    let D := E.comap padWord
    have h : D ≤ C := by
      intro x hx
      obtain ⟨y,hy⟩ := p (show padWord x ∈ E from hx)
      exact (pad_injective (show padWord y.val = padWord x from hy)) ▸ y.property
    have pd : pad D = E := by
      ext x
      constructor
      · rintro ⟨w,rfl⟩
        exact w.property
      · intro hx
        obtain ⟨y,rfl⟩ := p hx
        exact ⟨⟨y.val,hx⟩,rfl⟩
    rw [← pd] at q u
    exact ⟨D,h,(finrank_pad D).symm.trans q,(eq D).symm.trans u⟩

open scoped Classical in
/-- The distance and dimension hypotheses alone force the exact
attainable ranks for all subcodes of each individual length-31 parent. -/
theorem complete_spectrum31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank B C = 10) (k r : ℕ) :
    (∃ D : Space 31, D ≤ C ∧ Module.finrank B D = k ∧
      Module.finrank B (Submodule.span B {w | w ∈ D ∧ wt w = 12}) = r) ↔
      k ≤ 10 ∧ r ≤ k ∧ (k = 5 → r ≠ 1) ∧ (k = 6 → 5 ≤ r) ∧ (7 ≤ k → r = k) := by
  have hw := Base31.forced C hd hk
  rw [pad_spectrum, Min32.complete_spectrum (pad C) ((allowed_pad C).mpr hw)
    ((finrank_pad C).trans hk), (zero_count C hw hk).2]
  omega

end
end LeanPool.ShortBinaryCodes.General.Min31
