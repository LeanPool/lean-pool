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

public import LeanPool.ShortBinaryCodes.Peer32Size
public import LeanPool.ShortBinaryCodes.Peer32Core

/-! The component of a parent is characterized by a set of words intrinsic to the code. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

open Group32 Relation

variable {D E U V : Space 32} {p : P}

theorem core_compare (a : Carries D U p) (b : Carries E V p) :
    Core D = Core E ↔ Core U = Core V := by
  constructor
  · intro h
    ext w
    rw [core_move a.symm w,core_move b.symm w,h]
  · intro h
    ext w
    rw [core_move a w,core_move b w,h]

open scoped Classical in
theorem transport_stabilizer (a : Carries D U p) (b : Carries E V p)
    (h : isometries D ≤ isometries E) : isometries U ≤ isometries V := by
  intro q hq
  have r : p*q*p⁻¹ ∈ isometries D :=
    (a.trans (show Carries U U q from hq)).trans a.symm
  have v := (b.symm.trans (show Carries E E _ from h r)).trans b
  change Carries V V q
  simpa [mul_assoc] using v

open scoped Classical in
theorem core_to_affine (h : Standard D) (a : Carries D E p) :
    Core E = flat ↔ p ∈ affine := by
  rw [← flat_perm]
  constructor
  · intro e w
    have z := core_move a w
    rw [e,core_base h] at z
    exact z
  · intro k
    ext w
    rw [core_move a.symm w,core_base h,← (flat_perm p⁻¹).mpr (affine.inv_mem
      ((flat_perm p).mp k)) w]

theorem part_iff_flat (h : Optimal D) : basePart D ↔ Core D = flat := by
  constructor
  · rintro (⟨p,g,v⟩|⟨p,g,v⟩)
    · exact (core_to_affine (.inl rfl) v).mpr g
    · exact (core_to_affine (.inr rfl) v).mpr g
  · intro e
    rcases h.cases with a|a
    · obtain ⟨p,g⟩ := a.symm
      exact .inl ⟨p,(core_to_affine (.inl rfl) (show Carries D3 D p from g)).mp e,g⟩
    · obtain ⟨p,g⟩ := a.symm
      exact .inr ⟨p,(core_to_affine (.inr rfl) (show Carries D5 D p from g)).mp e,g⟩

theorem chart (h : Optimal D) : ∃ p : P, Standard (acted D p) := by
  rcases h.cases with ⟨p,g⟩|⟨p,g⟩
  · exact ⟨p,.inl (fixed (show Carries D D3 p from g))⟩
  · exact ⟨p,.inr (fixed (show Carries D D5 p from g))⟩

theorem standard_reach (s : Standard D) : ReflTransGen Across D3 D := by
  rcases s with rfl|rfl
  · exact .refl
  · exact reach_five

theorem component_core (D E : Space 32) (d : Optimal D) (e : Optimal E) :
    ReflTransGen Across D E ↔ Core D = Core E := by
  obtain ⟨p,s⟩ := chart d
  rw [← across_transport p,core_compare (act D p) (act E p),core_base s,eq_comm,
    ← part_iff_flat (e.transfer (same (act E p))),← component_base]
  have a := standard_reach s
  exact ⟨a.trans,(reach_swap a).trans⟩

open scoped Classical in
theorem same_core_of_stab {A : Space 32} (s : Standard A) (d : Optimal D)
    (h : isometries A ≤ isometries D) : Core D = flat := by
  have sub := core_subset_flat s h
  let f : Core D → flat := fun x => ⟨x.val,sub x.property⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg
    (fun z : flat => z.val) eq)
  have size := (core_size d).trans flat_size.symm
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at size
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩).2
  refine Set.Subset.antisymm sub ?_
  intro w hw
  obtain ⟨x,g⟩ := onto ⟨w,hw⟩
  have z : x.val = w := congrArg (fun y : flat => y.val) g
  exact z ▸ x.property

end
end LeanPool.ShortBinaryCodes.General.Peer32
