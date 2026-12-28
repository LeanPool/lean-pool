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

public import LeanPool.ShortBinaryCodes.Peer32Mirror

/-! Every ordered cross-type edge can be taken to any other by a graph automorphism. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Group32 Relation
variable {A B D E U V : Space 32}

/-- Transport of ordered pairs by automorphisms of the cross-type graph. -/
def Along (D E U V : Space 32) : Prop :=
  ∃ f : Equiv.Perm (Space 32), f D = U ∧ f E = V ∧
    ∀ X Y, Across X Y ↔ Across (f X) (f Y)

theorem Along.flip (h : Along D E U V) : Along E D V U := by
  obtain ⟨f,d,e,a⟩ := h
  exact ⟨f,e,d,a⟩

theorem Along.symm (h : Along D E U V) : Along U V D E := by
  obtain ⟨f,rfl,rfl,a⟩ := h
  refine ⟨f.symm,f.symm_apply_apply _,f.symm_apply_apply _,fun X Y => ?_⟩
  simpa using (a (f.symm X) (f.symm Y)).symm

theorem Along.trans (h : Along D E U V) (k : Along U V A B) : Along D E A B := by
  obtain ⟨f,rfl,rfl,a⟩ := h
  obtain ⟨g,rfl,rfl,b⟩ := k
  exact ⟨f.trans g,rfl,rfl,fun X Y => (a X Y).trans (b _ _)⟩

/-- Action of a change of coordinates on all length-32 subspaces. -/
def movement (p : P) : Equiv.Perm (Space 32) where
  toFun X := acted X p
  invFun X := acted X p⁻¹
  left_inv X := by dsimp only; rw [← acted_mul,mul_inv_cancel,acted_id]
  right_inv X := by dsimp only; rw [← acted_mul,inv_mul_cancel,acted_id]

theorem movement_edge (p : P) (D E : Space 32) :
    Along D E (acted D p) (acted E p) := by
  refine ⟨movement p,rfl,rfl,fun X Y => ⟨fun g => g.map p,fun g => ?_⟩⟩
  change Across (acted X p) (acted Y p) at g
  have q := g.map p⁻¹
  rwa [← acted_mul,← acted_mul,mul_inv_cancel,acted_id,acted_id] at q

theorem mirror_pair (D E : Space 32) :
    Along D E (Polar.reflect D) (Polar.reflect E) := by
  refine ⟨Polar.reflection,rfl,rfl,fun X Y => ⟨Polar.flip_edge,fun g => ?_⟩⟩
  change Across (Polar.reflect X) (Polar.reflect Y) at g
  simpa only [Polar.twice] using Polar.flip_edge g

theorem reverse_base :
    Along D3 (acted D5 matchPerm) (acted D5 matchPerm) D3 := by
  have different : Polar.Mirror (acted D5 matchPerm) (acted D3 matchPerm⁻¹) :=
    ⟨D5,D3,_,_,.inr ⟨rfl,rfl⟩,Polar.aligned,act _ _,act _ _⟩
  have h := mirror_pair D3 (acted D5 matchPerm)
  rw [Polar.reflect_base,Polar.reflected different] at h
  have g := h.trans (movement_edge matchPerm _ _)
  rwa [← acted_mul,inv_mul_cancel,acted_id] at g

theorem aligned_pair (t : Across D E) (a : Equivalent D D3) :
    Along D3 (acted D5 matchPerm) D E := by
  obtain ⟨p,u,v⟩ := shared_parent t.1 a (bridge_35 a t)
  have h := movement_edge p D3 (acted D5 matchPerm)
  rwa [fixed u,← acted_mul,fixed v] at h

theorem any_pair (t : Across D E) : Along D3 (acted D5 matchPerm) D E := by
  rcases t.1.1.cases with a|a
  · exact aligned_pair t a
  · exact reverse_base.trans (aligned_pair t.flip (bridge_53 a t)).flip

theorem arcs (D E U V : Space 32) (t : Across D E) (u : Across U V) :
    ∃ f : Equiv.Perm (Space 32), f D = U ∧ f E = V ∧
      ∀ X Y, Across X Y ↔ Across (f X) (f Y) :=
  (any_pair t).symm.trans (any_pair u)

theorem homogeneous (D E : Space 32) (d : Optimal D) (e : Optimal E) :
    ∃ f : Equiv.Perm (Space 32), f D = E ∧
      ∀ X Y, Across X Y ↔ Across (f X) (f Y) := by
  obtain ⟨U,a,_⟩ := alternative D d
  obtain ⟨V,b,_⟩ := alternative E e
  obtain ⟨f,h,_,w⟩ := arcs _ _ _ _ a b
  exact ⟨f,h,w⟩

end
end LeanPool.ShortBinaryCodes.General.Peer32
