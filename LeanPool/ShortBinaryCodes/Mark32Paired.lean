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

/-! The second alternative in the signed-moment formula on explicit
representatives. Only sixteen pairs per mark have to be tested. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

/-- Functional represented by the chosen base and orbit sample. -/
def index (e : Bool) (i : Tag) : Form (Mark32.base e) :=
  form (rows e) (base_spec e).2 (enc (sample i))

theorem bit_zero (e : Bool) (i : Tag) : index e i = 0 ↔ i = 0 := by
  rw [← zero_mark,← (bits_injective (rows e)).eq_iff]
  unfold index
  rw [bits_form]
  rfl

open scoped Classical in
theorem index_single (e : Bool) (i : Tag) (hi : i ≠ 0) :
    Single (index e i) ↔ i = 3 := by
  rw [← repeats e]
  have eq (j : Fin 32) : index e i = coordinate (Mark32.base e) j ↔
      enc (sample i) = column (rows e) j := by
    rw [← (bits_injective (rows e)).eq_iff]
    unfold index Mark32.base
    rw [bits_form,bits_coordinate]
  constructor
  · rintro ⟨j,h⟩
    have ne : j ≠ 0 := by
      rintro rfl
      exact hi ((bit_zero e i).mp (h.trans (LinearMap.ext (base_zero e))))
    exact ⟨j,ne,(eq j).mp h⟩
  · rintro ⟨j,_,h⟩
    exact ⟨j,(eq j).mpr h⟩

/-- Embed the four indices as the labels one to four. -/
private def place (t : Fin 4) : Fin 10 := ⟨t.val+1,by omega⟩

private theorem even_pair (e : Bool) (i : Tag) (j l : Fin 32) (jl : j < l)
    (h : enc (sample i) = column (rows e) j + column (rows e) l) :
    ∃ n : Fin 16, j.val = 2*n.val ∧ l.val = 2*n.val+1 := by
  have same (t : Fin 4) :
      column (rows e) j (place t) = column (rows e) l (place t) := by
    have z : ∀ v : Tag, ∀ k : Fin 4, enc (sample v) (place k) = 0 := by
      decide +kernel
    have a := z i t
    rw [h,Pi.add_apply] at a
    exact (by decide +kernel : ∀ r s : B, r + s = 0 → r = s) _ _ a
  have d : ∀ e : Bool, ∀ j l : Fin 32, j < l →
      (∀ t : Fin 4, column (rows e) j (place t) =
        column (rows e) l (place t)) → j.val / 2 = l.val / 2 := by
    decide +kernel
  have u := d e j l jl same
  exact ⟨⟨j.val/2,by omega⟩,by simp; omega,by simp; omega⟩

/-- The same trace-one set works for both exponents. -/
def paired (i : Tag) : Bool :=
  ![false,false,false,true,false,true,false,true,true,false] i

theorem index_double (e : Bool) (i : Tag) :
    Double (index e i) ↔ paired i = true := by
  let a : Fin 16 → Fin 32 := fun j => ⟨2*j.val,by omega⟩
  let b : Fin 16 → Fin 32 := fun j => ⟨2*j.val+1,by omega⟩
  have tab : ∀ e : Bool, ∀ i : Tag,
      (∃ n, enc (sample i) = column (rows e) (a n) + column (rows e) (b n)) ↔
        paired i = true := by
    unfold a b
    decide +kernel
  have eq (j l : Fin 32) : index e i = coordinate (Mark32.base e) j + coordinate (Mark32.base e) l ↔
      enc (sample i) = column (rows e) j + column (rows e) l := by
    rw [← (bits_injective (rows e)).eq_iff]
    have sum (u v : Form (Mark32.base e)) :
        bits (rows e) (u+v) = bits (rows e) u + bits (rows e) v := rfl
    unfold index
    rw [bits_form,sum]
    unfold Mark32.base
    rw [bits_coordinate,bits_coordinate]
  rw [← tab e i]
  constructor
  · rintro ⟨j,l,jl,h⟩
    have q := (eq _ _).mp h
    obtain ⟨n,v,w⟩ := even_pair e i j l jl q
    rw [show j = a n from Fin.ext v, show l = b n from Fin.ext w] at q
    exact ⟨n,q⟩
  · rintro ⟨n,q⟩
    exact ⟨a n,b n,by unfold a b; simp, (eq _ _).mpr q⟩

end
end LeanPool.ShortBinaryCodes.General.Bisect32
