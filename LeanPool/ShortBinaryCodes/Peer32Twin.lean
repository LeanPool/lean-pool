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

public import LeanPool.ShortBinaryCodes.Peer32Distance
public import LeanPool.ShortBinaryCodes.Peer32Component

/-! Equality of the groups on the same set of coordinates identifies the opposite vertex. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Group32 Relation

variable {A B D E : Space 32} {p : P}

open scoped Classical in
/-- An additional stabilizer test for the point representatives in the metric certificate. -/
def Moved : Prop := ∀ E : Space 32, orbit D5 E → E ≠ D5 →
  ¬ isometries D3 ≤ isometries E

open scoped Classical in
theorem rigid_orbit (m : Moved) (s : Standard A) (r : orbit A E)
    (g : isometries D3 ≤ isometries E) : E = A := by
  rcases s with rfl|rfl
  · obtain ⟨p,hp,k⟩ := r
    have f : isometries D3 ≤ isometries (acted D5 p) := by
      have e := transport_stabilizer k (act D5 p) (common_group card3 card5).le
      exact g.trans e
    have a : acted D5 p = D5 := by
      by_contra ne
      exact m _ ⟨p,hp,act _ _⟩ ne f
    have b : p ∈ isometries D5 := by
      have z := act D5 p
      rw [a] at z
      exact z
    rw [← common_group card3 card5] at b
    exact carries_unique_image k b
  · by_contra ne
    exact m E r ne g

theorem only_poles (m : Moved) (s : Poles A B) (e : Optimal E)
    (g : isometries A ≤ isometries E) : E = A ∨ E = B := by
  have r := (part_iff_flat e).mpr (same_core_of_stab s.std e g)
  have v : isometries D3 ≤ isometries E := by
    rcases s.std with rfl|rfl
    · exact g
    · rw [common_group card3 card5]
      exact g
  exact (s.part.mp r).imp (fun a => rigid_orbit m s.std a v)
    (fun a => rigid_orbit m s.flip.std a v)

open scoped Classical in
theorem antipode (h : Five) (m : Moved) (D E : Space 32)
    (d : Optimal D) (e : Optimal E) :
    Farthest D E ↔ E ≠ D ∧ isometries D = isometries E := by
  refine ⟨fun a => (antipode_group h d a).2,?_⟩
  rintro ⟨ne,k⟩
  obtain ⟨p,V,s⟩ := paired d
  have v := transport_stabilizer (act D p) (act E p) k.le
  have t := (only_poles m s (e.transfer (same (act E p))) v).resolve_left
    (fun a => ne (perm_inj p a))
  exact (far_move (act D p) (act E p)).mpr ((far_std h s _).mpr t)

open scoped Classical in
theorem group_pair (h : Five) (m : Moved) (D : Space 32) (d : Optimal D) :
    ∃! E, Optimal E ∧ E ≠ D ∧ isometries D = isometries E := by
  obtain ⟨E,t,u⟩ := unique_far h D d
  refine ⟨E,antipode_group h d t,?_⟩
  intro X x
  exact u _ ((antipode h m D X d x.1).mpr x.2)

theorem opposite_type (h : Five) (d : Optimal D) (t : Farthest D E) : ¬ Equivalent D E := by
  obtain ⟨p,V,s⟩ := paired d
  have v := (far_std h s _).mp ((far_move (act D p) (act E p)).mp t)
  intro e
  have z := ((same (act D p)).symm.trans e).trans (same (act E p))
  rw [v] at z
  rcases s with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at z
  · exact inequivalent z
  · exact inequivalent z.symm

end
end LeanPool.ShortBinaryCodes.General.Peer32
