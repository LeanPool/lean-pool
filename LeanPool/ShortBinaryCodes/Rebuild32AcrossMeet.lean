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

public import LeanPool.ShortBinaryCodes.Rebuild32Across

/-! The intersection under any even-part alignment consists precisely of the even words. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Mark32
noncomputable section

private theorem odd_sum {C : Space 32} (hc : parityAt C 0) (w v : W)
    (a : w ∈ C) (b : v ∈ C) (x : wt w % 2 ≠ 0) (y : wt v % 2 ≠ 0) :
    wt (w+v) % 2 = 0 := by
  apply (hc _ (C.add_mem a b)).mp
  exact (by decide +kernel : ∀ m n : B, m ≠ 0 → n ≠ 0 → m+n = 0) (w 0) (v 0)
    (mt (hc _ a).mp x) (mt (hc _ b).mp y)

/-- Even-part equivalence between distinct types cannot carry an odd word. -/
theorem even_alignment {C D : Space 32} (hc : parityAt C 0) (hd : parityAt D 0)
    (ne : ¬ Equivalent C D) (p : P)
    (h : ∀ w : W, wt w % 2 = 0 → (w ∈ C ↔ pull p w ∈ D))
    (w : W) (a : w ∈ C) :
    pull p w ∈ D ↔ wt w % 2 = 0 := by
  refine ⟨fun b => ?_,fun e => (h w e).mp a⟩
  by_contra hw
  apply ne
  refine ⟨p,fun v => ?_⟩
  change v ∈ C ↔ pull p v ∈ D
  by_cases hv : wt v % 2 = 0
  · exact h v hv
  constructor
  · intro k
    have t := (h (w+v) (odd_sum hc w v a k hw hv)).mp (C.add_mem a k)
    rw [map_add] at t
    exact (D.add_mem_iff_right b).mp t
  · intro k
    have t := odd_sum hd (pull p w) (pull p v) b k
      (by rwa [pull_weight]) (by rwa [pull_weight])
    rw [← map_add,pull_weight] at t
    apply (C.add_mem_iff_right a).mp
    apply (h (w+v) t).mpr
    rw [map_add]
    exact D.add_mem b k

theorem across_exact (w : W) (a : w ∈ Mark32.rep (false, 2)) :
    pull crossPerm w ∈ Mark32.rep (true,2) ↔ wt w % 2 = 0 := by
  have ne : ¬ Equivalent (Mark32.rep (false,2)) (Mark32.rep (true,2)) := by
    intro e
    have b : false = true := congrArg Prod.fst (Mark32.unique (false,2) (true,2) e)
    contradiction
  exact even_alignment (C:=Mark32.rep (false,2)) (D:=Mark32.rep (true,2))
    (model_parity false 2) (model_parity true 2) ne crossPerm across_even w a

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
