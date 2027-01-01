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

public import LeanPool.ShortBinaryCodes.Mark32Lift

/-! Normalize a nonzero first block to one. Only a five-element
Frobenius orbit remains. The zero first block has two separate cases. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mark32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

/-- One of ten indices for the orbits of possible columns in a fixed base. -/
abbrev Tag := Fin 10

/-- Representatives. The Frobenius orbits in the second block are represented
by 0, 1, 2, 3, 6, 7, 8 and 9. -/
def sample : Tag → Pair :=
  ![(0,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,6),(1,7),(1,8),(1,9)]

open scoped Classical in
theorem normal_form (e : Bool) (u : Pair) :
    ∃ (i : Tag) (k : K), u = act e k (sample i) := by
  obtain ⟨x,y⟩ := u
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      exact ⟨0,(0,0),rfl⟩
    have hit : ∀ b : Bool, ∀ z : I, z ≠ 0 → ∃ a : A, (rot b ^ a.val) 1 = z := by
      decide +kernel
    obtain ⟨a,ha⟩ := hit e y hy
    exact ⟨2,(a,0),Prod.ext ((by decide +kernel : ∀ a : A, 0 = (R ^ a.val) 0) a) ha.symm⟩
  have orbit_x : ∀ z : I, z ≠ 0 → ∃ a : A, (R ^ a.val) 1 = z := by
    decide +kernel
  obtain ⟨a,ha⟩ := orbit_x x hx
  have orbit_y : ∀ z : I, ∃ i : Tag, ∃ j : J, (sample i).1 = 1 ∧
      (F ^ j.val) (sample i).2 = z := by
    decide +kernel
  obtain ⟨i,j,hx,hy⟩ := orbit_y ((rot e ^ a.val)⁻¹ y)
  refine ⟨i,(a,j),Prod.ext ?_ ?_⟩
  · have z : ∀ j : J, (F ^ j.val) 1 = 1 := by decide +kernel
    change x = (R ^ a.val) ((F ^ j.val) (sample i).1)
    rw [hx,z,ha]
  · change y = (rot e ^ a.val) ((F ^ j.val) (sample i).2)
    rw [hy]
    exact ((rot e ^ a.val).apply_symm_apply y).symm

private theorem present (i : Tag) : (sample i).1 = 0 ∨ (sample i).1 = 1 := by
  revert i
  decide +kernel

private theorem empty_first (i : Tag) : (sample i).1 = 0 → (sample i).2 = 0 ∨ (sample i).2 = 1 := by
  revert i
  decide +kernel

open scoped Classical in
theorem normal_unique (e : Bool) (i j : Tag) (k : K) :
    sample i = act e k (sample j) ↔
      i = j ∧ (i = 0 ∨ k.1 = 0) ∧ (i.val < 4 ∨ k.2 = 0) := by
  obtain ⟨a,b⟩ := k
  have z : ∀ b : J, (F ^ b.val) 0 = 0 := by decide +kernel
  have o : ∀ b : J, (F ^ b.val) 1 = 1 := by decide +kernel
  have lo : ∀ a : A, (R ^ a.val) 0 = 0 := by decide +kernel
  have hi : ∀ e : Bool, ∀ a : A, (rot e ^ a.val) 0 = 0 := by decide +kernel
  have first : move (a,b) 0 = 0 := by
    change (R ^ a.val) ((F ^ b.val) 0) = 0
    rw [z,lo]
  have second : highMove e (a,b) 0 = 0 := by
    change (rot e ^ a.val) ((F ^ b.val) 0) = 0
    rw [z,hi]
  have origin : act e (a,b) (sample 0) = sample 0 := Prod.ext first second
  have at_zero : ∀ i : Tag, sample i = sample 0 → i = 0 := by decide +kernel
  have spin : ∀ i j : Tag, ∀ b : J,
      sample i = ((F ^ b.val) (sample j).1, (F ^ b.val) (sample j).2) ↔
        i = j ∧ (i.val < 4 ∨ b = 0) := by decide +kernel
  constructor
  · intro h
    have x : (sample i).1 = move (a,b) (sample j).1 := congrArg Prod.fst h
    have y : (sample i).2 = highMove e (a,b) (sample j).2 := congrArg Prod.snd h
    by_cases oj : j = 0
    · subst j
      have hi := at_zero _ (h.trans origin)
      subst i
      exact ⟨rfl, .inl rfl, .inl (by decide)⟩
    have ha : a = 0 := by
      rcases present j with l|l
      · rw [l,first] at x
        have i0 : i ≠ 0 := by
          intro h0
          subst i
          have t : (sample j).2 = 0 :=
            (highMove e (a,b)).injective (y.symm.trans second.symm)
          exact oj (at_zero _ (Prod.ext l t))
        have si := (empty_first i x).resolve_left (fun t => i0 (at_zero _ (Prod.ext x t)))
        have sj := (empty_first j l).resolve_left (fun t => oj (at_zero _ (Prod.ext l t)))
        rw [si,sj] at y
        change 1 = (rot e ^ a.val) ((F ^ b.val) 1) at y
        rw [o] at y
        exact (by decide +kernel : ∀ e : Bool, ∀ a : A, 1 = (rot e ^ a.val) 1 → a = 0) _ _ y
      · have si := (present i).resolve_left fun t =>
          (by decide : (1:I) ≠ 0) ((move (a,b)).injective (l ▸ (x.symm.trans (t.trans first.symm))))
        rw [si,l] at x
        change 1 = (R ^ a.val) ((F ^ b.val) 1) at x
        rw [o] at x
        exact (by decide +kernel : ∀ a : A, 1 = (R ^ a.val) 1 → a = 0) _ x
    subst a
    have g := (spin i j b).mp h
    exact ⟨g.1, .inr rfl, g.2⟩
  · rintro ⟨rfl,h,t⟩
    rcases h with rfl|ha
    · exact origin.symm
    · change a = 0 at ha
      subst a
      exact (spin _ _ b).mpr ⟨rfl,t⟩

end
end LeanPool.ShortBinaryCodes.General.Mark32
