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

public import LeanPool.ShortBinaryCodes.Pin32Force

/-! The canonical two classes obtained by clearing any uncovered coordinate.
The zero coordinate of each target is labelled zero throughout. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pin32
open Sep32 Sharp32 Sharp32.Orbit32
noncomputable section

theorem zero_shifted (r : Rows) (hz : ∀ t : Fin 10, r t.succ 0 = 0) :
    ∀ x : shifted r 0, x.val 0 = 0 := by
  have le : shifted r 0 ≤ LinearMap.ker (LinearMap.proj 0 : Output →ₗ[B] B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    change row r 0 t 0 = 0
    simp [row,hz]
  exact fun x => le x.property

theorem zero3 : ∀ x : shifted rows3 0, x.val 0 = 0 :=
  zero_shifted rows3 (by decide +kernel)

theorem zero5 : ∀ x : shifted rows5 0, x.val 0 = 0 :=
  zero_shifted rows5 (by decide +kernel)

/-- An equivalence of cleared codes already respects their unique zero positions. -/
theorem aligned_zero {D E : Space 32} {i j : Fin 32}
    (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hi : ∀ x : D, x.val i = 0) (hj : ∀ x : E, x.val j = 0)
    (e : Equivalent D E) : aligned D E i j := by
  obtain ⟨p,hp⟩ := e
  refine ⟨p,zero_unique D hw hk ?_ hi,hp⟩
  intro x
  exact hj ⟨pull p x.val,(hp x.val).mp x.property⟩

theorem classify_zero (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (i : Fin 32) (hi : ∀ x : D, x.val i = 0) :
    aligned D (shifted rows3 0) i 0 ∨ aligned D (shifted rows5 0) i 0 := by
  obtain ⟨j,eq⟩ := rep_covers D hw hk
  have z := (zeros_pos_iff _).mpr ⟨i,hi⟩
  rw [eq.zeros,(rep_spec j).2.2.2] at z
  have c : j = 1 ∨ j = 3 := by omega
  rcases c with rfl | rfl
  · exact .inl (aligned_zero hw hk hi zero3 eq)
  · exact .inr (aligned_zero hw hk hi zero5 eq)

open scoped Classical in
theorem classify (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank B C = 10) (i : Fin 32) (h : uncovered C i) :
    aligned (C.map (clear i)) (shifted rows3 0) i 0 ∨
    aligned (C.map (clear i)) (shifted rows5 0) i 0 :=
  classify_zero _ (allowed_clear C hd hk i h) ((rank_clear C hd i).trans hk)
    i (zero_clear C i)

open scoped Classical in
theorem classify_map (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank B C = 10) (i : Fin 32) (h : uncovered C i) :
    ∃ C' : Space 32, aligned C C' i 0 ∧
      (C'.map (clear 0) = shifted rows3 0 ∨ C'.map (clear 0) = shifted rows5 0) := by
  rcases classify C hd hk i h with a|b
  · obtain ⟨C',e,t⟩ := align_map a
    exact ⟨C',e,.inl t⟩
  · obtain ⟨C',e,t⟩ := align_map b
    exact ⟨C',e,.inr t⟩

open scoped Classical in
theorem separate : ¬ Equivalent (shifted rows3 0) (shifted rows5 0) :=
  fun e => (by decide : (1 : Fin 4) ≠ 3) (rep_unique 1 3 e)

/-- Relative to arbitrary marks giving parity, equivalence descends to the
cleared codes. The two original marks need not be unique. -/
theorem descend {C E : Space 32} {i j : Fin 32} (hi : parityAt C i)
    (hj : parityAt E j) (e : Equivalent C E) :
    aligned (C.map (clear i)) (E.map (clear j)) i j :=
  align_clear (align hi hj e)

theorem same_type {C E : Space 32} {i j : Fin 32} (hi : parityAt C i)
    (hj : parityAt E j) (e : Equivalent C E)
    (h3 : Equivalent (C.map (clear i)) (shifted rows3 0))
    (h5 : Equivalent (E.map (clear j)) (shifted rows5 0)) : False :=
  separate (h3.symm.trans ((descend hi hj e).equivalent.trans h5))

open scoped Classical in
theorem exclusive (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank B C = 10) {i j : Fin 32} (hi : uncovered C i) (hj : uncovered C j)
    (h3 : aligned (C.map (clear i)) (shifted rows3 0) i 0)
    (h5 : aligned (C.map (clear j)) (shifted rows5 0) j 0) : False :=
  same_type ((uncovered_iff C hd hk i).mp hi) ((uncovered_iff C hd hk j).mp hj)
    (Equivalent.refl C) h3.equivalent h5.equivalent

end
end LeanPool.ShortBinaryCodes.General.Pin32
