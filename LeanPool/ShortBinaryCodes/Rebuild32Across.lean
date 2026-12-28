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

public import LeanPool.ShortBinaryCodes.Mark32Classes

/-! A common even subcode for the two marked models of type 2. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Mark32
noncomputable section

/-- Pull the coordinates of the cubic model back to those of the quintic model. -/
def crossPerm : P where
  toFun := ![0,1,31,30,18,19,13,12,24,25,7,6,10,11,21,20,9,8,22,23,27,26,4,5,17,16,14,15,3,2,28,29]
  invFun := ![0,1,29,28,22,23,11,10,17,16,12,13,7,6,26,27,25,24,4,5,15,14,18,19,8,9,21,20,30,31,3,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

namespace Cross

/-- The map between the two presentations of the common even subcode. -/
def change (e : Bool) : P := if e then crossPerm.symm else crossPerm

/-- Generator rows after inserting the column of tag two. -/
def g (e : Bool) := row (insertColumn (Mark32.rows e) (enc (sample 2))) 0

theorem generator (e : Bool) (i : Fin 10) : g e i ∈ Mark32.rep (e,2) := row_mem _ _ _

/-- Remove the coefficient of the unique generator nonzero at coordinate zero. -/
def erase (e : Bool) : W →ₗ[B] W where
  toFun w := w + w 0 • g e 5
  map_add' x y := by
    simp only [Pi.add_apply,add_smul]
    exact add_add_add_comm _ _ _ _
  map_smul' c w := by
    simp only [Pi.smul_apply,smul_add,smul_eq_mul,mul_smul,RingHom.id_apply]

/-- The generator row selected by the corresponding bit, or the zero word. -/
def piece (e : Bool) (k : ℕ) (i : Fin 10) : W :=
  if k.testBit i.val then g e i else 0

/-- The sum of the generator rows selected by a ten-bit coefficient vector. -/
def blend (e : Bool) (k : ℕ) : W :=
  piece e k 0 + piece e k 1 + piece e k 2 + piece e k 3 + piece e k 4 +
    piece e k 5 + piece e k 6 + piece e k 7 + piece e k 8 + piece e k 9

theorem piece_mem (e : Bool) (k : ℕ) (i : Fin 10) : piece e k i ∈ Mark32.rep (e,2) := by
  unfold piece
  split
  · exact generator _ _
  · exact (Mark32.rep _).zero_mem

theorem blend_mem (e : Bool) (k : ℕ) : blend e k ∈ Mark32.rep (e,2) := by
  unfold blend
  repeat' first | apply (Mark32.rep (e,2)).add_mem | exact piece_mem _ _ _

/-- Coordinates of the transferred rows in the opposite generator basis. -/
def mask (e : Bool) : Fin 10 → ℕ :=
  if e then ![27,4,6,18,30,0,728,908,988,786]
  else ![19,6,2,26,14,0,398,656,322,842]

theorem checked (e : Bool) (i : Fin 10) :
    pull (change e) (erase e (g e i)) = blend (!e) (mask e i) := by
  funext j
  exact (by decide +kernel : ∀ (b : Bool) (r : Fin 10) (s : Fin 32),
    pull (change b) (erase b (g b r)) s = blend (!b) (mask b r) s) e i j

theorem transport (e : Bool) (w : W) (hw : w ∈ Mark32.rep (e, 2)) :
    pull (change e) (erase e w) ∈ Mark32.rep (!e,2) := by
  change w ∈ Submodule.span B (Set.range (g e)) at hw
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hw
  rw [map_sum,map_sum]
  apply (Mark32.rep (!e,2)).sum_mem
  intro i _
  rw [map_smul,map_smul,checked]
  exact (Mark32.rep _).smul_mem _ (blend_mem _ _)

theorem even (e : Bool) (w : W) (hw : w ∈ Mark32.rep (e, 2)) (he : wt w % 2 = 0) :
    pull (change e) w ∈ Mark32.rep (!e,2) := by
  have z : w 0 = 0 := (model_parity e 2 w hw).mpr he
  have eq : erase e w = w := by
    change w + w 0 • g e 5 = _
    rw [z,zero_smul,add_zero]
  have q := transport e w hw
  rwa [eq] at q

end Cross

theorem across_even (w : W) (he : wt w % 2 = 0) :
    w ∈ Mark32.rep (false,2) ↔ pull crossPerm w ∈ Mark32.rep (true,2) := by
  refine ⟨fun h => Cross.even false w h he,fun h => ?_⟩
  have q : pull crossPerm.symm (pull crossPerm w) ∈ Mark32.rep (false,2) :=
    Cross.even true _ h (by rw [pull_weight]; exact he)
  exact (pull crossPerm).symm_apply_apply w ▸ q

theorem across_two : ∃ p : P, ∀ w : W,
    (w ∈ Mark32.rep (false,2) ∧ wt w = 12) ↔
    (pull p w ∈ Mark32.rep (true,2) ∧ wt (pull p w) = 12) := by
  refine ⟨crossPerm,fun w => ?_⟩
  rw [pull_weight]
  by_cases h : wt w = 12
  · rw [across_even w (by rw [h])]
  · simp only [h,and_false]

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
