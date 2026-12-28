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

public import LeanPool.ShortBinaryCodes.Min31Limit
import all LeanPool.ShortBinaryCodes.Min31Moments
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moments and restrictions for the codimension of a light-word span. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

variable {n : ℕ} (C D : Space n)

open scoped Classical in
private theorem count_true {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℤ) = ∑ i, if p i then (1:ℤ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

open scoped Classical in
private theorem sum_columns [Fintype (Form C)] (g : Form C → ℤ) :
    (∑ a, mult C a * g a) = ∑ i, g (coord C i) := by
  simp only [mult, count_true, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

open scoped Classical in
private theorem sum_columns_square [Fintype (Form C)] :
    (∑ a, mult C a * mult C a) = orderedCount C 0 := by
  have e (f g : Form C) : f + g = 0 ↔ g = f := by
    constructor
    · intro h
      exact LinearMap.ext fun x =>
        (by decide : ∀ u v : ZMod 2, u+v=0 → v=u) _ _ (LinearMap.congr_fun h x)
    · rintro rfl
      exact LinearMap.ext fun x => (by decide : ∀ u : ZMod 2, u+u=0) _
  rw [sum_columns C (mult C), orderedCount, count_true, Fintype.sum_prod_type]
  simp only [mult, count_true, e]

open scoped Classical in
private theorem consecutive (a : ℤ) : 0 ≤ a*(a-1) := by
  by_cases h : a ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

open scoped Classical in
/-- Restricting the columns of a binary code to a subcode can concentrate
a given column only by using equal pairs. The tangent parameter is integral. -/
theorem restriction_collision (h : D ≤ C) (a : Form D) (j : ℤ) :
    2*j*mult D a + n ≤ orderedCount C 0 +
      j*(j+1)*2^(Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) D) := by
  let : Finite (Form C) := Finite.of_injective (fun f : Form C => (f : C → ZMod 2))
    (fun _ _ e => LinearMap.ext (congrFun e))
  let : Fintype (Form C) := Fintype.ofFinite _
  let p (f : Form C) := f.comp (Submodule.inclusion h) = a
  let I (f : Form C) : ℤ := if p f then 1 else 0
  have size : (∑ f, I f) =
      (2:ℤ)^(Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) D) := by
    have hc := restriction_count C D h a
    change Nat.card {f : Form C // p f} * _ = _ at hc
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    have eq : (univ.filter p).card =
        (2:ℕ)^(Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) D) := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2)
        (Module.finrank (ZMod 2) D))
      rw [hc, ← pow_add, Nat.sub_add_cancel (Submodule.finrank_mono h)]
    rw [show (∑ f, I f) = _ from (count_true p).symm, eq]
    simp
  have linear : (∑ f, mult C f * I f) = mult D a := by
    rw [sum_columns, mult, count_true]
    rfl
  have total : (∑ f, mult C f) = (n:ℤ) := by
    simpa using sum_columns C (fun _ => 1)
  have term (f : Form C) (_ : f ∈ univ) :
      2*j*(mult C f * I f) + mult C f ≤ mult C f * mult C f + j*(j+1)*I f := by
    by_cases q : p f
    · simp only [I, ite_eq_left q]
      linarith only [consecutive (mult C f - j)]
    · simp only [I, ite_eq_right q]
      linarith only [consecutive (mult C f)]
  have z := sum_le_sum term
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, linear, total,
    sum_columns_square, size] at z
  exact z

end
end LeanPool.ShortBinaryCodes.General.LowDual
