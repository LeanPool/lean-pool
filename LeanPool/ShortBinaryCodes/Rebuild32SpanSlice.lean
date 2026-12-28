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

public import LeanPool.ShortBinaryCodes.Mark32Enumerator

/-! The weight-twelve words killed by a form generate its kernel.
The character estimate also handles a zero form and a zero column. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Finset Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
noncomputable section

variable {D : Space 32}

open scoped Classical in
theorem bias_twelve_bounds (h : Allowed D) (k : Module.finrank B D = 10)
    (f : Form D) (hf : f ≠ 0) : -10 ≤ bias f 12 ∧ bias f 12 ≤ 70 := by
  obtain ⟨_,u,v⟩ := slices h k f hf
  split at u <;> split at v <;> omega

open scoped Classical in
theorem bias_twelve_zero (D : Space 32) : bias (0 : Form D) 12 = (countAt D 12 : ℤ) := by
  let : Fintype D := Fintype.ofFinite _
  simpa [bias,bin] using bin_sum D 12

theorem bias_twelve_cleared (h : Allowed D) (k : Module.finrank B D = 10)
    {i : Fin 32} (hz : ∀ x : D, x.val i = 0) : bias (0 : Form D) 12 = 310 := by
  have pos := (zeros_pos_iff D).mpr ⟨i,hz⟩
  obtain ⟨_,a,_⟩ := (spectrum D h k).resolve_left (fun g => pos.ne' g.1)
  rw [bias_twelve_zero,a]
  rfl

open scoped Classical in
private theorem slice_identity (f g : Form D)
    (c : ∀ x : D, wt x.val = 12 → f x = 0 → g x = 0) :
    bias (0 : Form D) 12 + bias f 12 = bias g 12 + bias (g + f) 12 := by
  let : Fintype D := Fintype.ofFinite _
  unfold bias
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hw : wt x.val = 12
  · simp only [ite_eq_left hw,LinearMap.add_apply,LinearMap.zero_apply,ite_true]
    have check : ∀ r s : B, (r = 0 → s = 0) →
        1 + (if r = 0 then (1:ℤ) else -1) =
        (if s = 0 then 1 else -1) + (if s+r = 0 then 1 else -1) := by
      decide +kernel
    exact check _ _ (c x hw)
  · simp [hw]

open scoped Classical in
/-- On any allowed ten-dimensional space, the annihilator of the weight-twelve
slice of a kernel consists exactly of zero and the defining form. -/
theorem slice_vanish (h : Allowed D) (k : Module.finrank B D = 10) (f g : Form D)
    (c : ∀ x : D, wt x.val = 12 → f x = 0 → g x = 0) :
    g = 0 ∨ g = f := by
  have z : 246 ≤ bias (0 : Form D) 12 := by
    rw [bias_twelve_zero]
    rcases spectrum D h k with a|a <;> rw [a.2.1] <;> decide
  have lo : -10 ≤ bias f 12 := by
    by_cases hf : f = 0
    · rw [hf]
      omega
    exact (bias_twelve_bounds h k f hf).1
  by_contra! hn
  have ne : g+f ≠ 0 := by
    intro a
    exact hn.2 ((bit_eq g f).mp (fun x => DFunLike.congr_fun a x))
  have a := (bias_twelve_bounds h k g hn.1).2
  have b := (bias_twelve_bounds h k (g+f) ne).2
  have t := slice_identity f g c
  omega

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
