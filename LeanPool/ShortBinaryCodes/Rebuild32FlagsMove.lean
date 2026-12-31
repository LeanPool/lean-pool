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

public import LeanPool.ShortBinaryCodes.Peer32Cross
public import LeanPool.ShortBinaryCodes.Peer32Swap
import all LeanPool.ShortBinaryCodes.Aut32Moves

/-! All translations act on either standard parent. The matching permutation
of a cross edge takes translations to translations. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Finset Sep32 Sharp32 Sharp32.Orbit32 Mass32 Deep32 Hyper32 Peer32
noncomputable section

theorem join_twice : ∀ a x : Fin 32, Odd32.join a (Odd32.join a x) = x := by
  decide +kernel

/-- Translation by a five-bit vector in the coordinate labelling of D3 and D5. -/
def addPoint (a : Fin 32) : P where
  toFun := Odd32.join a
  invFun := Odd32.join a
  left_inv := join_twice a
  right_inv := join_twice a

theorem addPoint_hit : ∀ i j : Fin 32, addPoint (Odd32.join i j) j = i := by
  decide +kernel

private theorem rotation_add (a : Fin 32) : R * addPoint a = addPoint (R a) * R := by
  have law : ∀ i j : Fin 32, R (addPoint i j) = addPoint (R i) (R j) := by decide +kernel
  exact Equiv.Perm.ext (law a)

theorem match_add (a : Fin 32) :
    matchPerm * addPoint a = addPoint (matchPerm a) * matchPerm := by
  have law : ∀ i j : Fin 32, matchPerm (addPoint i j) =
      addPoint (matchPerm i) (matchPerm j) := by decide +kernel
  exact Equiv.Perm.ext (law a)

open scoped Classical in
theorem addPoint_parent (A : Space 32) (h : A = D3 ∨ A = D5) (a : Fin 32) :
    Carries A A (addPoint a) := by
  have r : R ∈ isometries A :=
    h.elim (fun e => e.symm ▸ stable3) (fun e => e.symm ▸ stable5)
  by_cases ha : a = 0
  · rw [ha,show addPoint 0 = 1 by apply Equiv.Perm.ext; decide +kernel]
    exact fun _ => Iff.rfl
  obtain ⟨k,rfl⟩ := reaches a ha
  clear ha
  induction k with
  | zero =>
    have t : addPoint 1 = Group32.T := by apply Equiv.Perm.ext; decide +kernel
    rw [pow_zero,Equiv.Perm.one_apply,t]
    exact Group32.shift A h
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    have t := congrArg (fun p : P => p * R⁻¹) (rotation_add ((R ^ k) 1))
    change R * addPoint ((R ^ k) 1) * R⁻¹ = addPoint (R ((R ^ k) 1)) * R * R⁻¹ at t
    rw [mul_inv_cancel_right] at t
    rw [← t]
    exact Carries.trans (Carries.trans r ih) (Carries.symm r)

variable {D E : Space 32}

open scoped Classical in
/-- An equivalence of optimal parents can be chosen to match a prescribed point. -/
theorem matched_parent (d : Optimal D) (s : Equivalent D E) (i j : Fin 32) :
    ∃ p : P, Carries D E p ∧ p j = i := by
  obtain ⟨A,hA,p,hp⟩ : ∃ A, (A = D3 ∨ A = D5) ∧ ∃ p, Carries A D p := by
    rcases d.cases with e|e
    · exact ⟨D3,.inl rfl,e.symm⟩
    · exact ⟨D5,.inr rfl,e.symm⟩
  obtain ⟨q,hq⟩ := (same hp).trans s
  let a := Odd32.join (p i) (q j)
  refine ⟨_,hp.symm.trans ((addPoint_parent A hA a).trans hq),?_⟩
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,show addPoint a (q j) = p i from addPoint_hit _ _]
  exact p.symm_apply_apply i

open scoped Classical in
/-- A word common to a code and its transposition is fixed by that transposition.
The difference has weight at most two, even if both positions are the same. -/
theorem swap_common (d : Optimal D) (i j : Fin 32) (h : Carries D E (Equiv.swap i j)) :
    ∀ w : W, w ∈ D ⊓ E → w i = w j := by
  intro w hw
  let v : W := w + fun k => w (Equiv.swap i j k)
  have hv : v ∈ E := E.add_mem hw.2 ((h w).mp hw.1)
  have sub : (univ.filter fun k => v k ≠ 0) ⊆ ({i,j} : Finset (Fin 32)) := by
    intro k hk
    by_contra g
    have a : k ≠ i := fun e => g (mem_insert.mpr (.inl e))
    have b : k ≠ j := fun e => g (mem_insert.mpr (.inr (mem_singleton.mpr e)))
    apply (mem_filter.mp hk).2
    change w k + w (Equiv.swap i j k) = 0
    rw [Equiv.swap_apply_of_ne_of_ne a b,Class32.cancel]
  have small : wt v ≤ 2 := (card_le_card sub).trans card_le_two
  have zero : (⟨v,hv⟩ : E) = 0 := by
    by_contra ne
    exact (by decide : ¬ 12 ≤ 2) (((d.transfer (same h)).1 _ ne).trans small)
  have eq := congrArg (fun x : E => x.val i) zero
  change w i + w (Equiv.swap i j i) = 0 at eq
  rwa [Equiv.swap_apply_left,Class32.sumzero] at eq

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
