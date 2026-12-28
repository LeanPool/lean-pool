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

public import LeanPool.ShortBinaryCodes.Peer32Shell

/-! Last three layers and the distance distribution at every root. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

variable {D E : Space 32}

open scoped Classical in
theorem visits_six : visits 6 D3 = 64512 := by
  have q : ∀ E, Walk 6 D3 E ↔ orbit D3 E := by
    refine fun E => ⟨fun w => (type_iff _ (.inl rfl) _).mpr
      ⟨component_base.mp w.reach,?_⟩,same_six coverage (.inl ⟨rfl,rfl⟩)⟩
    exact ((parity w).resolve_right (by rintro ⟨u,_⟩; contradiction)).2
  exact (Nat.card_congr (Equiv.subtypeEquivRight q)).trans (orbit_count (.inl rfl))

open scoped Classical in
theorem visits_seven : visits 7 D3 = 64512 := by
  have q : ∀ E, Walk 7 D3 E ↔ orbit D5 E := by
    refine fun E => ⟨fun w => (type_iff _ (.inr rfl) _).mpr
      ⟨component_base.mp w.reach,?_⟩,fun g => ?_⟩
    · exact ((parity w).resolve_left (by rintro ⟨u,_⟩; contradiction)).2
    by_cases h : E = D5
    · rw [h]
      exact poles_seven coverage (.inl ⟨rfl,rfl⟩)
    exact (coverage E g h).pad (by decide) rfl
  exact (Nat.card_congr (Equiv.subtypeEquivRight q)).trans (orbit_count (.inr rfl))

theorem unique_last : shellCount 7 D3 = 1 := by
  obtain ⟨E,h,t⟩ := opposite_vertex D3 opt3
  rw [shellCount,Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext ((t _ x.property).trans (t _ y.property).symm)⟩,⟨⟨E,h⟩⟩⟩

/-- The eight shell sizes from the vertex in the graph on edges between types. -/
def Profile (D : Space 32) :=
  shellCount 0 D = 1 ∧ shellCount 1 D = 31 ∧ shellCount 2 D = 620 ∧
  shellCount 3 D = 8215 ∧ shellCount 4 D = 46221 ∧ shellCount 5 D = 56265 ∧
  shellCount 6 D = 17670 ∧ shellCount 7 D = 1

theorem profile_of_visits (v1 : visits 1 D3 = 31) (v2 : visits 2 D3 = 621)
    (v3 : visits 3 D3 = 8246) (v4 : visits 4 D3 = 46842) (d : Optimal D) :
    Profile D := by
  have a := layer_sub 0
  have b := layer_sub 1
  have c := layer_sub 2
  have e := layer_sub 3
  have f := layer_sub 4
  have g := layer_sub 5
  norm_num only [Nat.reduceAdd] at a b c e f g
  rw [unique_centre,v2] at a
  rw [v1,v3] at b
  rw [v2,v4] at c
  rw [v3] at e
  rw [v4,visits_six] at f
  rw [unique_last,visits_seven] at g
  unfold Profile
  simp only [uniform d,initial_zero,initial_one,v1,unique_last,true_and,and_true]
  omega

end
end LeanPool.ShortBinaryCodes.General.Peer32
