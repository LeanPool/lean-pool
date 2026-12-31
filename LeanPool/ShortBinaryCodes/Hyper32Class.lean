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

public import LeanPool.ShortBinaryCodes.Hyper32Fill

/-! Classification by transversals, with and without the all-one word. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

open Hit32 (transversals invariant)

theorem nine_exists (C : Space 32) (h : Eligible C) :
    ∃ i : Fin 9, Equivalent C (nine i) := by
  have surj : Function.Surjective slot := by
    rintro (i|i)
    · exact (show ∀ j : Fin 4, ∃ k : Fin 9, slot k = .inl j by decide +kernel) i
    · exact (show ∀ j : Fin 5, ∃ k : Fin 9, slot k = .inr j by decide +kernel) i
  obtain ⟨u,e⟩ := covers C h
  obtain ⟨i,rfl⟩ := surj u
  exact ⟨i,e⟩

theorem nine_classes :
    ∃ R : Fin 9 → Space 32,
      (∀ i, Eligible (R i) ∧ transversals (R i) = score i) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Eligible C → ∃! i, Equivalent C (R i) := by
  refine ⟨nine,fun i => ⟨valid _,nine_score i⟩,nine_unique,?_⟩
  intro C h
  obtain ⟨i,he⟩ := nine_exists C h
  exact ⟨i,he,fun j hj => nine_unique j i (hj.symm.trans he)⟩

theorem classification {C E : Space 32} (hc : Eligible C) (he : Eligible E) :
    Equivalent C E ↔ transversals C = transversals E := by
  refine ⟨invariant,fun h => ?_⟩
  obtain ⟨i,hi⟩ := nine_exists C hc
  obtain ⟨j,hj⟩ := nine_exists E he
  rw [invariant hi,invariant hj,nine_score,nine_score] at h
  obtain rfl := score_injective h
  exact hi.trans hj.symm

theorem classified (C : Space 32) (h : Eligible C) (i : Fin 9) :
    Equivalent C (nine i) ↔ transversals C = score i := by
  rw [classification h (E := nine i) (valid (slot i)),nine_score]

theorem by_radius (C : Space 32) (hc : far C) (kc : Module.finrank B C = 10) :
    Eligible C ↔ ∃ y : W, distance C y = 12 :=
  ⟨fun h => (radius_iff_extension _ hc kc).mpr h.2.2,
    fun h => ⟨hc,kc,(radius_iff_extension _ hc kc).mp h⟩⟩

open scoped Classical in
theorem five_classes :
    ∃ R : Fin 5 → Space 32,
      (∀ i, Eligible (R i) ∧ ones ∈ R i) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Eligible C → ones ∈ C → ∃! i, Equivalent C (R i) := by
  refine ⟨model,model_spec,model_distinct,?_⟩
  intro C h ho
  obtain ⟨i,he⟩ := containing C h ho
  exact ⟨i,he,fun j hj => model_distinct j i (hj.symm.trans he)⟩

end
end LeanPool.ShortBinaryCodes.General.Hyper32
