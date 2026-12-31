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

public import LeanPool.ShortBinaryCodes.Peer32Circulant

/-! Local action of the pointwise stabilizer of a cross-type edge. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

variable {f : Equiv.Perm (Space 32)}

open scoped Classical in
theorem star_action (g : Iso f) {D : Space 32} (fix : f D = D)
    (l : X → Space 32) (inj : Function.Injective l)
    (edge : ∀ i, Across D (l i)) (all : ∀ {E}, Across D E → ∃ i, E = l i)
    (thin : ∀ i j, Thin D (l i) (l j) ↔ signed (j - i)) (z : f (l 0) = l 0) :
    ∃ a : X, signed a ∧ ∀ i, f (l i) = l (a * i) := by
  have r : ∀ i, ∃ j, f (l i) = l j := by
    intro i
    apply all
    have w := (g _ _).mp (edge i)
    rwa [fix] at w
  choose t u using r
  have it : Function.Injective t := fun i j h =>
    inj (f.injective ((u i).trans ((congrArg l h).trans (u j).symm)))
  let p : Equiv.Perm X := Equiv.ofBijective t (Finite.injective_iff_bijective.mp it)
  have eq (i : X) : f (l i) = l (p i) := u i
  have h : RingIso p := by
    intro i j
    have b := move_thin g D (l i) (l j)
    rwa [fix,eq,eq,thin,thin] at b
  obtain ⟨s,k⟩ := local_linear h (inj ((eq _).symm.trans z))
  exact ⟨_,s,fun i => (eq i).trans (congrArg _ (k i))⟩

open scoped Classical in
theorem compatible {a b : X} (s : signed a) (t : signed b)
    (g : ∀ i : X, i ≠ 0 → partner i ≠ 0 → partner (b * i) = a * partner i) :
    ∃ u : Y, a = doublePower u ∧ b = doublePower u := by
  exact (by decide +kernel : ∀ a b : X, signed a → signed b →
    (∀ i : X, i ≠ 0 → partner i ≠ 0 → partner (b*i) = a * partner i) →
    ∃ u : Y, a = doublePower u ∧ b = doublePower u) a b s t g

open scoped Classical in
theorem at_edge (g : Iso f) (u : f D3 = D3) (v : f (left 0) = left 0) :
    ∃ b : Y, (∀ j, f (left j) = left (doublePower b * j)) ∧
      ∀ i, f (right i) = right (doublePower b * i) := by
  obtain ⟨a,sa,x⟩ := star_action g u left left_inj left_edge left_all thin_left v
  obtain ⟨b,sb,y⟩ := star_action g v right right_inj right_edge right_all thin_right
    (by rw [right_zero,u])
  have nz : ∀ a : X, signed a → ∀ i : X, i ≠ 0 → a*i ≠ 0 := by decide +kernel
  have e (i : X) (hi : i ≠ 0) (h : partner i ≠ 0) :
      partner (b*i) = a*partner i := by
    have d := (g _ _).mp (build_pair i h)
    rw [x,y] at d
    exact force_pair (nz _ sb _ hi) (nz _ sa _ h) d
  obtain ⟨c,rfl,rfl⟩ := compatible sa sb e
  exact ⟨c,x,y⟩

end Squares

end
end LeanPool.ShortBinaryCodes.General.Peer32
