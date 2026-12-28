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

public import LeanPool.ShortBinaryCodes.Deep32Profile
public import LeanPool.ShortBinaryCodes.Hyper32Edge
public import LeanPool.ShortBinaryCodes.Hyper32Catalogue

/-! Sharp covering radius at ten dimensions and parent incidence for arbitrary labels. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

/-- The covering radius is at most twelve even without knowing whether
there is an extension. The minimum distance assumption is on C, not its dual. -/
theorem cover_bound (C : Space 32) (h : far C) (k : Module.finrank B C = 10)
    (y : W) : ∃ x : C, wt (x.val+y) ≤ 12 := by
  obtain ⟨x,hx⟩ := nearest C y
  exact ⟨x,hx.trans_le (bound C h k y)⟩

theorem extendible (C : Space 32) (h : far C) (k : Module.finrank B C = 10) :
    (∃ y, layer C y 12) ↔ Liftable C := by
  simp_rw [layer_iff]
  exact radius_iff_extension C h k

open scoped Classical in
theorem no_constant (C : Space 32) (h : far C) (k : Module.finrank B C = 10)
    (one : ones ∉ C) : (∃ y, layer C y 12) ↔ Allowed C := by
  simp_rw [layer_iff]
  exact radius_criterion C h k one

theorem one_or_two (C : Space 32) (hc : Eligible C) :
    parentCount C = 1 ∨ parentCount C = 2 := by
  obtain ⟨i,hi⟩ := nine_exists C hc
  rw [parentCount_congr hi,(entry i).2]
  exact (show ∀ j, degrees j = 1 ∨ degrees j = 2 by decide +kernel) i

open scoped Classical in
theorem avoid_constant (C : Space 32) (hc : Eligible C) :
    ones ∉ C ↔ Allowed C := by
  refine ⟨avoiding C hc,fun h a => ?_⟩
  have eq : extension C = C := sup_eq_left.mpr
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr a))
  have hd := (extension_spec C h hc.2.1).2
  rw [eq,hc.2.1] at hd
  contradiction

end
end LeanPool.ShortBinaryCodes.General.Hyper32
