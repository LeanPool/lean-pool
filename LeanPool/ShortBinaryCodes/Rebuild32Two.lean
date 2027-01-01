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

public import LeanPool.ShortBinaryCodes.Hit32Words

/-! Exact recognition of a mask with two set bits. All argument sizes
are covered. Bit operations are performed on natural numbers. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
open Finset Sep32 Sharp32 Mass32
open Odd32 (I idx)
noncomputable section

open scoped Classical in
/-- The predicate holds on precisely two distinct elements. -/
def ExactlyTwo {α : Type} (A : α → Prop) :=
  ∃ i j, i ≠ j ∧ ∀ k, A k ↔ k = i ∨ k = j

open scoped Classical in
theorem nonzero (x : ℕ) : x ≠ 0 ↔ ∃ i, x.testBit i = true := by
  refine ⟨fun h => ?_,?_⟩
  · by_contra! n
    apply h
    apply Nat.eq_of_testBit_eq
    intro j
    simp [n]
  rintro ⟨i,t⟩ rfl
  simp at t

open scoped Classical in
theorem drop_law (x : ℕ) (h : x ≠ 0) :
    ∃ i, x.testBit i = true ∧ ∀ j,
      (x &&& (x-1)).testBit j = true ↔ x.testBit j = true ∧ j ≠ i := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases e : x % 2 = 1
    · refine ⟨0,Nat.mod_two_eq_one_iff_testBit_zero.mp e,?_⟩
      have g : (x-1)/2 = x/2 := by omega
      rintro (_|j)
      · rw [Nat.testBit_and];simp [show (x-1) % 2 = 0 by omega]
      rw [Nat.testBit_and];simp [Nat.testBit_succ,g]
    have z : x % 2 = 0 := by omega
    have r : (x-1)/2 = x/2-1 := by omega
    obtain ⟨i,b,q⟩ := ih (x/2) (by omega) (by omega)
    refine ⟨i+1,by rw [Nat.testBit_succ];exact b,?_⟩
    rintro (_|j)
    · rw [Nat.testBit_and];simp [z]
    rw [Nat.testBit_and]
    simpa only [Nat.testBit_and,Nat.testBit_succ,r,Nat.succ_ne_succ_iff] using q j

open scoped Classical in
theorem singleton_law (x : ℕ) :
    (x ≠ 0 ∧ x &&& (x-1) = 0) ↔ ∃ i, ∀ j, x.testBit j = true ↔ j = i := by
  by_cases z : x = 0
  · subst x
    refine ⟨fun r => (r.1 rfl).elim,?_⟩
    rintro ⟨i,h⟩
    have k := (h i).mpr rfl
    simp at k
  obtain ⟨i,hi,g⟩ := drop_law x z
  refine ⟨fun t => ⟨i,fun j => ⟨fun b => ?_,fun h => h.symm ▸ hi⟩⟩,?_⟩
  · by_contra e
    have w := (g j).mpr ⟨b,e⟩
    rw [t.2] at w
    simp at w
  rintro ⟨a,q⟩
  refine ⟨z,?_⟩
  by_contra n
  obtain ⟨j,b⟩ := (nonzero _).mp n
  have k := (g j).mp b
  exact k.2 (((q j).mp k.1).trans ((q i).mp hi).symm)

open scoped Classical in
theorem drop_twice (x : ℕ) :
    let y := x &&& (x-1)
    y ≠ 0 ∧ y &&& (y-1) = 0 ↔ ExactlyTwo (fun j => x.testBit j = true) := by
  dsimp
  rw [singleton_law]
  by_cases z : x = 0
  · subst x
    constructor
    · rintro ⟨i,h⟩
      have t := (h i).mpr rfl
      simp at t
    rintro ⟨i,j,_,h⟩
    have t := (h i).mpr (Or.inl rfl)
    simp at t
  obtain ⟨i,b,g⟩ := drop_law x z
  constructor
  · rintro ⟨j,q⟩
    have k := (g j).mp ((q j).mpr rfl)
    refine ⟨i,j,k.2.symm,fun t => ?_⟩
    by_cases u : t = i
    · subst t; simp [b]
    simpa only [u,ne_eq,not_false_eq_true,and_true,false_or] using (g t).symm.trans (q t)
  rintro ⟨a,d,n,h⟩
  dsimp only at h
  rcases (h i).mp b with rfl|rfl
  · refine ⟨d,fun j => ?_⟩
    rw [g,h]
    by_cases r : j = i
    · subst j; simp [n]
    simp [r]
  refine ⟨a,fun j => ?_⟩
  rw [g,h]
  by_cases r : j = i
  · subst j; simp [n.symm]
  simp [r]

end
end LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
