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

public import LeanPool.Distance42.PointBound
public import LeanPool.Distance42.FlatMoments
public import LeanPool.Distance42.FlatOrth
public import Mathlib.Data.Fintype.Pi

/-! Multiplicity bounds and the gap at six for the full-support length-42 weight spectrum. -/

@[expose] public section
namespace FlatGap
open Finset FlatMoments
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

open scoped Classical in
/-- The set of messages of weight 24. -/
def centre (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) : Finset V :=
  univ.filter (fun v => weight i v = 24)

variable (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
  (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
  (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)

open scoped Classical in
theorem nz : ∀ v ∈ centre i, v ≠ (0 : V) := by
  intro v h e
  subst v
  simp [centre,weight] at h

include hv hw in
theorem orth : PointGap.Orthogonal (centre i) :=
  FlatOrth.even_filter hv i hw

include hv hn hw in
theorem upper :
    (count i 28 ≤ 5 ∨ count i 28 = 7) ∧
    ordered i = 2 * count i 28 ∧ count i 24 + 2 * count i 28 = 21 := by
  have h := moments i hv hn hw
  refine ⟨?_,h⟩
  change ordered i = 2 * count i 28 ∧ (centre i).card + 2 * count i 28 = 21 at h
  have odd : Odd (centre i).card := ⟨10 - count i 28,by omega⟩
  have gap := PointGap.odd_gap _ (nz i) (orth i hv hw) odd
  omega

open scoped Classical in
include hv hn hw in
theorem doubles [Fintype (V →ₗ[ZMod 2] ZMod 2)] :
    (∀ a, multiplicity i a ≤ 2) ∧
    (univ.filter fun a => multiplicity i a = 2).card = count i 28 ∧
    (count i 28 ≤ 5 ∨ count i 28 = 7) :=
  ⟨multiplicity_le_two i hv hn hw, double_count i hv hn hw, (upper i hv hn hw).1⟩

end
end FlatGap
