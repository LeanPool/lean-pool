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

public import LeanPool.ShortBinaryCodes.LowDualDefs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Separation by a linear form over the two-element field. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

variable {n : ℕ} (C : Space n)

open scoped Classical in
theorem span_low (h : ∀ f : Form C, (∀ x ∈ low C, f x = 0) → f = 0) :
    Submodule.span (ZMod 2) (low C) = ⊤ := by
  by_contra k
  obtain ⟨f,ne,sub⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr k)
  exact ne (h f (fun _ hx => sub (Submodule.subset_span hx)))

open scoped Classical in
theorem span_low_iff :
    Submodule.span (ZMod 2) (low C) = ⊤ ↔
      ∀ f : Form C, (∀ x ∈ low C, f x = 0) → f = 0 := by
  refine ⟨fun e f a => ?_,span_low C⟩
  have h : Submodule.span (ZMod 2) (low C) ≤ f.ker := Submodule.span_le.mpr a
  rw [e] at h
  exact LinearMap.ext (fun x => h (Submodule.mem_top : x ∈ (⊤ : Submodule (ZMod 2) C)))

open scoped Classical in
theorem span_low_of_nonzero
    (h : ∀ f : Form C, f ≠ 0 → ¬ ∀ x ∈ low C, f x = 0) :
    Submodule.span (ZMod 2) (low C) = ⊤ :=
  span_low C fun f k => Classical.byContradiction fun ne => h f ne k

end
end LeanPool.ShortBinaryCodes.General.LowDual
