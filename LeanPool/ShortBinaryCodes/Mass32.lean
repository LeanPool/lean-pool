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

public import LeanPool.ShortBinaryCodes.Mass32Layers
public import LeanPool.ShortBinaryCodes.Mass32Tuples
public import LeanPool.ShortBinaryCodes.Design32

/-! Distribution of distances in the whole binary cube.
The weight-twelve intersection numbers are now discharged by the design
theorem. Only the upper bound for odd centres remains an explicit input
for the exact covering statement. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mass32
open Finset
open Class32 (supp cancelFun)
noncomputable section

open scoped Classical in
theorem lower_layers (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    ∀ j : ℕ, j ≤ 6 → Nat.card {y : Class32.Word // layer D y j} = profile.getD j 0 * 2048 :=
  up_to_six D hd hk (Design32.intersections D hd hk)

open scoped Classical in
theorem tuple_counts (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {p : Vec32 × Vec32 // wt p.1 = 6 ∧ wt p.2 = 6 ∧
      p.1 ≠ p.2 ∧ p.1 + p.2 ∈ D} = 458304 ∧
    Nat.card {p : Vec32 × Vec32 × Vec32 //
      wt p.1 = 6 ∧ (wt p.2.1 = 6 ∧ p.1 ≠ p.2.1 ∧ p.1 + p.2.1 ∈ D) ∧
      (wt p.2.2 = 6 ∧ p.1 ≠ p.2.2 ∧ p.1 + p.2.2 ∈ D) ∧ p.2.1 ≠ p.2.2} = 89280 :=
  ⟨same_coset_pairs D hd hk,same_coset_triples D hd hk (Design32.intersections D hd hk)⟩

open scoped Classical in
theorem nearest_counts (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {y : Vec32 // multi D y = 1} = 492528 * 2048 ∧
    Nat.card {y : Vec32 // multi D y = 2} = 184512 * 2048 ∧
    Nat.card {y : Vec32 // multi D y = 3} = 14880 * 2048 :=
  six_multiplicities D hd hk (Design32.intersections D hd hk)

open scoped Classical in
theorem residual_counts (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {y : Class32.Word // wt y % 2 = 0 ∧ ∀ x : D, 8 ≤ wt (x.val+y)} = 320199 * 2048 ∧
    Nat.card {y : Class32.Word // wt y % 2 = 1 ∧ ∀ x : D, 7 ≤ wt (x.val+y)} = 842208 * 2048 ∧
    ∃ y : Class32.Word, ∀ x : D, 8 ≤ wt (x.val+y) :=
  ⟨even_tail D hd hk (Design32.intersections D hd hk),odd_tail D hd hk,
   reaches_eight D hd hk (Design32.intersections D hd hk)⟩

open scoped Classical in
theorem layers_of_odd (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11)
    (hodd : ∀ y : Class32.Word, wt y % 2 = 1 → ∃ x : D, wt (x.val + y) ≤ 7) :
    (∀ y : Class32.Word, ∃ x : D, wt (x.val+y) ≤ 8) ∧
    (∃ y : Class32.Word, ∀ x : D, 8 ≤ wt (x.val+y)) ∧
    (∀ j : ℕ, Nat.card {y : Class32.Word // layer D y j} = profile.getD j 0 * 2048) :=
  layers D hd hk (Design32.intersections D hd hk) hodd

open scoped Classical in
theorem farthest_of_odd (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11)
    (hodd : ∀ y : Class32.Word, wt y % 2 = 1 → ∃ x : D, wt (x.val + y) ≤ 7) :
    Nat.card {y : Class32.Word // ∀ x : D, 8 ≤ wt (x.val+y)} = 320199 * 2048 ∧
    Nat.card {y : Class32.Word // layer D y 8} = 320199 * 2048 :=
  ⟨farthest D hd hk (Design32.intersections D hd hk) hodd,
   eighth_layer D hd hk (Design32.intersections D hd hk) hodd⟩

open scoped Classical in
theorem reachable_of_odd (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11)
    (hodd : ∀ y : Class32.Word, wt y % 2 = 1 → ∃ x : D, wt (x.val + y) ≤ 7) (j : ℕ) :
    (∃ y : Class32.Word, layer D y j) ↔ j ≤ 8 :=
  reachable D hd hk (Design32.intersections D hd hk) hodd j

end
end LeanPool.ShortBinaryCodes.General.Mass32
