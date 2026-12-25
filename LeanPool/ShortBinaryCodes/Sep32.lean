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

public import LeanPool.ShortBinaryCodes.Sep32Normalize

/-! Separation by a single dual word of weight six. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sep32

/-- Sum the entries at six specified positions along the orbit of one. -/
private def test (w : W) : ZMod 2 :=
  w ((R ^ 0) 1) + w ((R ^ 2) 1) + w ((R ^ 3) 1) + w ((R ^ 4) 1) + w ((R ^ 9) 1) + w ((R ^ 11) 1)

private theorem dual {w : W} (hw : w ∈ D5) : test w = 0 := by
  have checked : ∀ j, test (rows5 j) = 0 := by
    simp only [test, walk]
    decide +kernel
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨j,rfl⟩ := h
    exact checked _
  | zero => simp [test]
  | add x y _ _ hx hy =>
    have ha : test (x+y) = test x + test y := by
      simp only [test,Pi.add_apply]
      ac_rfl
    rw [ha, hx, hy, add_zero]
  | smul a x _ hx =>
    have hs : test (a • x) = a * test x := by
      simp only [test, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [hs, hx, mul_zero]

/-- Index of a generator row for each of the 31 tests. -/
private def witness : Fin 31 → Fin 11 := ![0,10,6,5,6,6,1,1,7,6,8,5,1,1,1,1,8,3,6,1,7,3,1,1,2,1,2,1,
    2,2,3]

private theorem fail (a : Fin 31) (ha : a ≠ 0) :
    let w := rows3 (witness a)
    w ((R ^ (a.val * 0)) 1) +
    w ((R ^ (a.val * 2)) 1) +
    w ((R ^ (a.val * 3)) 1) +
    w ((R ^ (a.val * 4)) 1) +
    w ((R ^ (a.val * 9)) 1) +
    w ((R ^ (a.val * 11)) 1) ≠ 0 := by
  simp only [walk]
  revert ha a
  decide +kernel

/-- There is no coordinate permutation between the two length-32 mother codes. -/
theorem inequivalent :
    ¬ ∃ p : Equiv.Perm (Fin 32), ∀ w : Fin 32 → ZMod 2,
      w ∈ D3 ↔ (fun i => w (p i)) ∈ D5 := by
  rintro ⟨p,hp⟩
  obtain ⟨q,a,hq,ha,hwalk⟩ := normalize (p := p) hp
  have hm : rows3 (witness a) ∈ D3 := Submodule.subset_span ⟨witness a,rfl⟩
  have hz := dual ((hq _).mp hm)
  simp only [test,hwalk] at hz
  exact fail a ha hz

end LeanPool.ShortBinaryCodes.General.Sep32
