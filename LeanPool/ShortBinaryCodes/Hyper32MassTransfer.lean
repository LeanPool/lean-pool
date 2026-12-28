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

public import LeanPool.ShortBinaryCodes.Hyper32MassFlags
public import LeanPool.ShortBinaryCodes.Deep32Base

/-! Transport of incidence counts and decomposition by the parent type. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Sharp32 Sep32 Sharp32.Orbit32 Group32
noncomputable section

/-- The number of optimal parents containing the code on the same 32 coordinates. -/
def parentCount (C : Space 32) : ℕ :=
  Nat.card {D : Space 32 // Deep32.far D ∧ Module.finrank B D = 11 ∧ C ≤ D}

theorem le_image {C D E F : Space 32} {p : P}
    (h : Carries C E p) (g : Carries D F p) (le : C ≤ D) : E ≤ F := by
  intro w hw
  exact (g.symm w).mpr (le ((h.symm w).mp hw))

private theorem card_transport (s t : Space 32 → Prop) (p : P)
    (h : ∀ E F : Space 32, Carries E F p → s E → t F) :
    Nat.card {E : Space 32 // s E} ≤ Nat.card {F : Space 32 // t F} := by
  let : Finite (Space 32) := finite_spaces
  let f : {E : Space 32 // s E} → {F : Space 32 // t F} := fun x =>
    ⟨x.val.map (pull p).toLinearMap,h _ _ (mem_map_pull p x.val) x.property⟩
  refine Nat.card_le_card_of_injective f ?_
  intro x y e
  have eq : x.val.map (pull p).toLinearMap = y.val.map (pull p).toLinearMap :=
    congrArg Subtype.val e
  apply Subtype.ext
  ext w
  rw [mem_map_pull p x.val,mem_map_pull p y.val,eq]

private theorem members_le {D D' : Space 32} (e : Equivalent D D') :
    Nat.card {C : Space 32 // Member D C} ≤ Nat.card {C : Space 32 // Member D' C} := by
  obtain ⟨p,hp⟩ := e
  refine card_transport _ _ p ?_
  rintro E F h ⟨le,k,o⟩
  have he : Equivalent E F := ⟨p,h⟩
  exact ⟨le_image h hp le,he.finrank.symm.trans k,(h ones).mp o⟩

theorem members_congr {D D' : Space 32} (e : Equivalent D D') :
    Nat.card {C : Space 32 // Member D C} = Nat.card {C : Space 32 // Member D' C} :=
  le_antisymm (members_le e) (members_le e.symm)

private theorem parents_le {D D' C C' : Space 32}
    (hd : Equivalent D D') (hc : Equivalent C C') : parentsIn D C ≤ parentsIn D' C' := by
  obtain ⟨p,hp⟩ := hc
  refine card_transport _ _ p ?_
  rintro E F h ⟨e,le⟩
  exact ⟨((show Equivalent E F from ⟨p,h⟩).symm.trans e).trans hd,le_image hp h le⟩

theorem parents_congr {D D' C C' : Space 32}
    (hd : Equivalent D D') (hc : Equivalent C C') :
    parentsIn D C = parentsIn D' C' :=
  le_antisymm (parents_le hd hc) (parents_le hd.symm hc.symm)

private theorem orbit_le {D D' C C' : Space 32}
    (hd : Equivalent D D') (hc : Equivalent C C') : orbitSize D C ≤ orbitSize D' C' := by
  obtain ⟨p,hp⟩ := hd
  refine card_transport _ _ p ?_
  rintro E F h ⟨⟨le,k,o⟩,e⟩
  have he : Equivalent E F := ⟨p,h⟩
  exact ⟨⟨le_image h hp le,he.finrank.symm.trans k,(h ones).mp o⟩,(he.symm.trans e).trans hc⟩

theorem orbit_congr {D D' C C' : Space 32}
    (hd : Equivalent D D') (hc : Equivalent C C') :
    orbitSize D C = orbitSize D' C' :=
  le_antisymm (orbit_le hd hc) (orbit_le hd.symm hc.symm)

open scoped Classical in
theorem far_congr {C E : Space 32} (e : Equivalent C E) (hc : Deep32.far C) :
    Deep32.far E := by
  obtain ⟨p,hp⟩ := e.symm
  intro x hx
  let y : C := ⟨pull p x.val,(hp _).mp x.property⟩
  have ny : y ≠ 0 := by
    intro he
    apply hx
    apply Subtype.ext
    apply (pull p).injective
    change pull p x.val = pull p 0
    rw [map_zero]
    exact congrArg (fun v : C => v.val) he
  exact (hc y ny).trans_eq (pull_weight p x.val)

private theorem optimal_of_eq {D E : Space 32} (hd : D = D3 ∨ D = D5)
    (e : Equivalent E D) :
    Deep32.far E ∧ Module.finrank B E = 11 :=
  ⟨far_congr e.symm (Deep32.extended_far D (parent_spec D hd).1),
    e.finrank.trans (parent_spec D hd).2⟩

open scoped Classical in
theorem parent_sum (C : Space 32) : parentCount C = parentsIn D3 C + parentsIn D5 C := by
  let : Finite (Space 32) := finite_spaces
  let T := {D : Space 32 // Deep32.far D ∧ Module.finrank B D = 11 ∧ C ≤ D}
  let S (D : Space 32) := {E : Space 32 // Equivalent E D ∧ C ≤ E}
  let f3 (x : S D3) : T := ⟨x.val,(optimal_of_eq (.inl rfl) x.property.1).1,
    (optimal_of_eq (.inl rfl) x.property.1).2,x.property.2⟩
  let f5 (x : S D5) : T := ⟨x.val,(optimal_of_eq (.inr rfl) x.property.1).1,
    (optimal_of_eq (.inr rfl) x.property.1).2,x.property.2⟩
  let f : S D3 ⊕ S D5 → T := Sum.elim f3 f5
  have sep (x : S D3) (y : S D5) (e : x.val = y.val) : False := by
    have g := x.property.1
    rw [e] at g
    exact inequivalent (g.symm.trans y.property.1)
  have inj : Function.Injective f := by
    rintro (x|y) (x'|y') h
    · have e : x = x' := Subtype.ext (congrArg (fun v : T => v.val) h)
      rw [e]
    · exact (sep x y' (congrArg Subtype.val h)).elim
    · exact (sep x' y (congrArg Subtype.val h.symm)).elim
    · have e : y = y' := Subtype.ext (congrArg (fun v : T => v.val) h)
      rw [e]
  have sur : Function.Surjective f := by
    rintro ⟨E,h,k,le⟩
    rcases parent_exhaustion E (Parent32.forced E h k) k with e|e
    · exact ⟨.inl ⟨E,e,le⟩,rfl⟩
    · exact ⟨.inr ⟨E,e,le⟩,rfl⟩
  have h := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_sum] at h
  exact h.symm

open scoped Classical in
theorem parents_nonzero (D C : Space 32) :
    parentsIn D C ≠ 0 ↔ ∃ E, Equivalent E D ∧ C ≤ E := by
  let : Finite (Space 32) := finite_spaces
  constructor
  · intro h
    obtain ⟨⟨E,e,g⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
    exact ⟨E,e,g⟩
  · rintro ⟨E,e,g⟩
    exact (show 0 < parentsIn D C from
      Nat.card_pos_iff.mpr ⟨⟨⟨E,e,g⟩⟩,inferInstance⟩).ne'

open scoped Classical in
theorem parents_zero_iff (D C : Space 32) (kc : Module.finrank B C = 10) (ho : ones ∈ C) :
    parentsIn D C = 0 ↔ ∀ E, Member D E → ¬ Equivalent E C := by
  constructor
  · intro zero E mem he
    have q := parents_pos mem.1
    rw [parents_congr (Equivalent.refl D) he,zero] at q
    omega
  · intro h
    by_contra hn
    obtain ⟨F,eq,le⟩ := (parents_nonzero D C).mp hn
    obtain ⟨p,hp⟩ := eq
    let E := C.map (pull p).toLinearMap
    have ce : Carries C E p := mem_map_pull p C
    have e : Equivalent C E := ⟨p,ce⟩
    exact h E ⟨le_image ce hp le,e.finrank.symm.trans kc,(ce ones).mp ho⟩ e.symm

theorem parentCount_congr {C E : Space 32} (e : Equivalent C E) :
    parentCount C = parentCount E := by
  rw [parent_sum,parent_sum,parents_congr (Equivalent.refl D3) e,
    parents_congr (Equivalent.refl D5) e]

end
end LeanPool.ShortBinaryCodes.General.Hyper32
