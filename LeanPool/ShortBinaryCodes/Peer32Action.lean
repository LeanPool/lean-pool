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

public import LeanPool.ShortBinaryCodes.Peer32Degree
public import LeanPool.ShortBinaryCodes.Peer32Generators

/-! Moving labelled spaces and their intersections without changing the graph. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Equiv.Perm (sign)
variable {D E C K : Space 32} {p q : P}

/-- Transport of a code along the permutation of its coordinate positions. -/
def acted (D : Space 32) (p : P) : Space 32 := D.map (pull p).toLinearMap

theorem act (D : Space 32) (p : P) : Carries D (acted D p) p := mem_map_pull p D

theorem same (h : Carries D E p) : Equivalent D E := ⟨p,h⟩

theorem acted_id (D : Space 32) : acted D 1 = D :=
  carries_unique_image (act D 1) (fun _ => Iff.rfl)

theorem acted_mul (D : Space 32) (p q : P) : acted D (p*q) = acted (acted D p) q :=
  carries_unique_image (act D _) ((act D p).trans (act _ q))

theorem fixed (h : Carries D E p) : acted D p = E := carries_unique_image (act D p) h

theorem perm_inj (p : P) : Function.Injective (fun D => acted D p) := by
  intro D E he
  have h := act D p
  change acted D p = acted E p at he
  rw [he] at h
  exact carries_unique_image h.symm (act E p).symm

theorem meet_move (h : Carries D E p) (g : Carries C K p) :
    Carries (D ⊓ C) (E ⊓ K) p := fun w => and_congr (h w) (g w)

theorem Adj.map (h : Adj D E) (p : P) : Adj (acted D p) (acted E p) :=
  ⟨h.1.transfer (same (act D p)),h.2.1.transfer (same (act E p)),
    fun eq => h.2.2.1 (perm_inj p eq),
    (same (meet_move (act D p) (act E p))).finrank.symm.trans h.2.2.2⟩

theorem not_same_map (h : ¬ Equivalent D E) (p : P) :
    ¬ Equivalent (acted D p) (acted E p) :=
  fun e => h (((same (act D p)).trans e).trans (same (act E p)).symm)

theorem opt3 : Optimal D3 := ⟨extended_far _ good3.2.1,good3.2.2⟩
theorem opt5 : Optimal D5 := ⟨extended_far _ good5.2.1,good5.2.2⟩

theorem member_image (m : Member D C) (p : P) : Member (acted D p) (acted C p) :=
  ⟨le_image (act C p) (act D p) m.1,(same (act C p)).finrank.symm.trans m.2.1,
    (act C p ones).mp m.2.2⟩

open scoped Classical in
theorem swap_conjugate (p : P) (i j : Fin 32) :
    Equiv.swap (p i) (p j) * p = p * Equiv.swap i j := by
  apply Equiv.Perm.ext
  intro x
  by_cases hi : x = i
  · subst x
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_left]
  by_cases hj : x = j
  · subst x
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.swap_apply_right,Equiv.swap_apply_right]
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
    (p.injective.ne hi) (p.injective.ne hj),Equiv.swap_apply_of_ne_of_ne hi hj]

theorem sign_equal (d : D = D3 ∨ D = D5) (a : Carries D E p)
    (b : Carries D E q) : sign p = sign q := by
  have h := parent_even d (a.trans b.symm)
  -- Prove the cancellation before evaluating the sign on concrete permutations.
  suffices ∀ f : P →* ℤˣ, f (p * q⁻¹) = 1 → f p = f q from this sign h
  intro f e
  rwa [map_mul, map_inv, mul_inv_eq_one] at e

theorem sign_fixed (d : Optimal D) (hp : Carries D D p) : sign p = 1 := by
  rcases d.cases with h|h
  · obtain ⟨q,hq⟩ := h.symm
    have g : Carries D3 D q := hq
    have u := sign_equal (.inl rfl) (g.trans hp) g
    rwa [map_mul,mul_eq_left] at u
  · obtain ⟨q,hq⟩ := h.symm
    have g : Carries D5 D q := hq
    have u := sign_equal (.inr rfl) (g.trans hp) g
    rwa [map_mul,mul_eq_left] at u

end
end LeanPool.ShortBinaryCodes.General.Peer32
