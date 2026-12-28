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

public import LeanPool.ShortBinaryCodes.Mass32
public import LeanPool.ShortBinaryCodes.Odd32
public import LeanPool.ShortBinaryCodes.Deep32Fibres

/-! The covering radius and all nine coset layers, with no conditional premises. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Deep32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open scoped Classical in
/-- Distances and counts of vectors in the ambient binary cube. -/
theorem distribution (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    (∀ y : W, ∃ x : D, wt (x.val+y) ≤ 8) ∧
    (∃ y : W, ∀ x : D, 8 ≤ wt (x.val+y)) ∧
    (∀ j : ℕ, Nat.card {y : W // layer D y j} = profile.getD j 0 * 2048) :=
  layers_of_odd D hd hk (Odd32.all_odd D hd hk)

open scoped Classical in
/-- Count actual elements of the quotient by their minimum weight. -/
theorem quotient_counts (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (j : ℕ) :
    Nat.card {s : W ⧸ D // ∃ y : W, D.mkQ y = s ∧ layer D y j} =
    [1,32,496,4960,35960,201376,691920,842208,320199].getD j 0 := by
  have h := (distribution D hd hk).2.2 j
  rw [class_card,total_words D hk] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2048) h

open scoped Classical in
theorem distances (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (j : ℕ) :
    (∃ y : W, layer D y j) ↔ j ≤ 8 :=
  reachable_of_odd D hd hk (Odd32.all_odd D hd hk) j

open scoped Classical in
theorem holes (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {y : W // ∀ x : D, 8 ≤ wt (x.val+y)} = 655767552 ∧
    Nat.card {y : W // layer D y 8} = 655767552 :=
  farthest_of_odd D hd hk (Odd32.all_odd D hd hk)

end
end LeanPool.ShortBinaryCodes.General.Deep32
