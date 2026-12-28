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

public import LeanPool.ShortBinaryCodes.Peer32Dilation

/-! The exceptional outer symmetry and the coordinate action on one component. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

open Relation
variable {D E : Space 32} {f : Equiv.Perm (Space 32)}

theorem reflected_iso : Iso Polar.reflection := by
  refine fun U V => ⟨Polar.flip_edge,fun t => ?_⟩
  change Across (Polar.reflect U) (Polar.reflect V) at t
  simpa only [Polar.twice] using Polar.flip_edge t

/-- Mirror symmetry followed by a coordinate change. -/
def reverse := Polar.reflection.trans (movement matchPerm)

theorem reversal : Iso reverse :=
  iso_seq reflected_iso (iso_move _)

theorem rev_start : reverse D3 = left 0 := by
  change acted (Polar.reflect D3) matchPerm = _
  rw [Polar.reflect_base,left_zero]

theorem rev_end : reverse (left 0) = D3 := by
  have g : Polar.Mirror (acted D5 matchPerm) (acted D3 matchPerm⁻¹) :=
    ⟨D5,D3,_,_,.inr ⟨rfl,rfl⟩,Polar.aligned,act _ _,act _ _⟩
  change acted (Polar.reflect (left 0)) matchPerm = _
  rw [left_zero,Polar.reflected g,← acted_mul,inv_mul_cancel,acted_id]

theorem rev_part (e : basePart D) : basePart (reverse D) := by
  refine root_part reversal ?_ _ e
  rw [rev_start]
  exact component_base.mp (.single (left_edge 0))

/-- Restricted to this component every ambient graph symmetry is a
coordinate permutation, possibly preceded by the polarity. -/
theorem rigidity (g : Iso f) :
    (∃ p : P, ∀ C, basePart C → f C = acted C p) ∨
    (∃ p : P, ∀ C, basePart C → f C = acted (Polar.reflect C) p) := by
  have e := (g _ _).mp (left_edge 0)
  rcases e.1.1.cases with d|d
  · exact .inl (coordinate_action g d)
  have t := iso_seq (iso_inv reversal) g
  have a : Equivalent ((reverse.symm.trans f) D3) D3 := by
    change Equivalent (f (reverse.symm D3)) D3
    rw [reverse.symm_apply_eq.mpr rev_end.symm]
    exact bridge_53 d e
  obtain ⟨p,h⟩ := coordinate_action t a
  right
  refine ⟨matchPerm*p,fun C c => ?_⟩
  have v := h _ (rev_part c)
  rw [Equiv.trans_apply,Equiv.symm_apply_apply] at v
  rw [acted_mul]
  exact v

/-- A symmetry of the graph acting trivially outside the base component. -/
def Supported (f : Equiv.Perm (Space 32)) : Prop :=
  Iso f ∧ ∀ C, ¬basePart C → f C = C

theorem base_D3 : basePart D3 := component_base.mp .refl

theorem base_left (j : X) : basePart (left j) := component_base.mp (.single (left_edge j))

open scoped Classical in
theorem stays (s : Supported f) (e : basePart D) : basePart (f D) := by
  by_contra w
  exact w ((f.injective (s.2 _ w)).symm ▸ e)

theorem on_base (g : Iso f) (k : basePart (f D3)) (C : Space 32) :
    basePart (f C) ↔ basePart C := by
  refine ⟨fun h => ?_,root_part g k C⟩
  have t : ReflTransGen Across (f D3) (f C) :=
    (reach_swap (component_base.mpr k)).trans (component_base.mpr h)
  have e : ReflTransGen Across D3 (f.symm (f D3)) := by rw [Equiv.symm_apply_apply]
  have a : ReflTransGen Across D3 (f.symm (f C)) := by
    have r (U : Space 32) (m : ReflTransGen Across (f D3) U) :
        ReflTransGen Across D3 (f.symm U) := by
      induction m with
      | refl => exact e
      | tail _ v ih => exact ih.tail ((iso_inv g _ _).mp v)
    exact r _ t
  rw [Equiv.symm_apply_apply] at a
  exact component_base.mp a

theorem same_part (e : Across D E) : basePart D ↔ basePart E :=
  ⟨fun h => component_base.mp ((component_base.mpr h).tail e),
    fun h => component_base.mp ((component_base.mpr h).tail e.flip)⟩

open scoped Classical in
theorem cut (g : Iso f) (k : basePart (f D3)) :
    ∃ z : Equiv.Perm (Space 32), Supported z ∧ ∀ C, basePart C → z C = f C := by
  let v (C : Space 32) := if basePart C then f C else C
  have b (C : Space 32) : basePart (v C) ↔ basePart C := by
    by_cases h : basePart C
    · rw [show v C = f C from ite_eq_left h,on_base g k]
    · rw [show v C = C from ite_eq_right h]
  have j : Function.Injective v := by
    intro X Y e
    have a : basePart X ↔ basePart Y := by rw [← b X,e,b Y]
    by_cases h : basePart X
    · rw [show v X = f X from ite_eq_left h,show v Y = f Y from ite_eq_left (a.mp h)] at e
      exact f.injective e
    · rwa [show v X = X from ite_eq_right h,show v Y = Y from ite_eq_right (h ∘ a.mpr)] at e
  let : Finite (Space 32) := Hyper32.finite_spaces
  let z : Equiv.Perm (Space 32) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp j)
  refine ⟨z,⟨?_,fun _ h => ite_eq_right h⟩,fun _ h => ite_eq_left h⟩
  intro C U
  change Across C U ↔ Across (v C) (v U)
  by_cases h : basePart C
  · by_cases w : basePart U
    · rw [show v C = f C from ite_eq_left h,show v U = f U from ite_eq_left w,g C U]
    · exact iff_of_false (fun t => w ((same_part t).mp h))
        (fun t => w ((b U).mp ((same_part t).mp ((b C).mpr h))))
  by_cases w : basePart U
  · exact iff_of_false (fun t => h ((same_part t).mpr w))
      (fun t => h ((b C).mp ((same_part t).mpr ((b U).mpr w))))
  rw [show v C = C from ite_eq_right h,show v U = U from ite_eq_right w]

end Squares

end
end LeanPool.ShortBinaryCodes.General.Peer32
