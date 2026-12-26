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

public import LeanPool.ShortBinaryCodes.Complement32Basic

/-! Coordinate equivalence, the all-ones extension and complements. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32
open Finset
noncomputable section

open scoped Classical in
/-- A permutation of all 32 coordinates transports code membership in both directions. -/
def Equivalent (D E : Space 32) : Prop :=
  ∃ p : Equiv.Perm (Fin 32), ∀ w : Fin 32 → ZMod 2, w ∈ D ↔ (fun i => w (p i)) ∈ E

/-- The linear equivalence given by precomposing a word with a coordinate permutation. -/
def pull (p : Equiv.Perm (Fin 32)) :
    (Fin 32 → ZMod 2) ≃ₗ[ZMod 2] (Fin 32 → ZMod 2) where
  toFun w i := w (p i)
  invFun w i := w (p.symm i)
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {C D E C' D' E' : Space 32}

theorem Equivalent.refl (C : Space 32) : Equivalent C C :=
  ⟨Equiv.refl _, fun _ => Iff.rfl⟩

theorem Equivalent.symm (h : Equivalent C D) : Equivalent D C := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.symm, fun w => ?_⟩
  simpa only [Equiv.symm_apply_apply] using (hp (fun i => w (p.symm i))).symm

theorem Equivalent.trans (h : Equivalent C D) (g : Equivalent D E) : Equivalent C E := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨q.trans p, fun w => (hp w).trans (hq _)⟩

open scoped Classical in
theorem pull_weight (p : Equiv.Perm (Fin 32)) (w : Fin 32 → ZMod 2) :
    wt (pull p w) = wt w := by
  have e := Equiv.sum_comp p (fun i => if w i ≠ 0 then (1 : ℕ) else 0)
  simp only [← card_filter] at e
  exact e

open scoped Classical in
theorem Equivalent.finrank (h : Equivalent C D) :
    Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) D := by
  obtain ⟨p,hp⟩ := h
  let e : C ≃ₗ[ZMod 2] D := {
    toFun := fun w => ⟨pull p w.val, (hp _).mp w.property⟩
    invFun := fun w => ⟨(pull p).symm w.val, (hp _).mpr (by
      change pull p ((pull p).symm w.val) ∈ D
      rw [LinearEquiv.apply_symm_apply]
      exact w.property)⟩
    left_inv := fun w => Subtype.ext ((pull p).symm_apply_apply w.val)
    right_inv := fun w => Subtype.ext ((pull p).apply_symm_apply w.val)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

open scoped Classical in
theorem Equivalent.allowed (h : Equivalent C D) (hw : Allowed C) : Allowed D := by
  obtain ⟨p,hp⟩ := h.symm
  intro x hx
  let y : C := ⟨pull p x.val, (hp x.val).mp x.property⟩
  have hy : y ≠ 0 := by
    intro he
    apply hx
    apply Subtype.ext
    apply (pull p).injective
    change pull p x.val = pull p 0
    rw [map_zero]
    exact congrArg (fun v : C => v.val) he
  have e : wt y.val = wt x.val := pull_weight p x.val
  rw [← e]
  exact hw y hy

open scoped Classical in
theorem Equivalent.zeros (h : Equivalent C D) : zeros C = zeros D := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype D := Fintype.ofFinite D
  obtain ⟨p,hp⟩ := h
  have e (i : Fin 32) : (∀ x : C, x.val (p i) = 0) ↔ ∀ x : D, x.val i = 0 := by
    constructor
    · intro hz x
      have hx : (fun j => x.val (p.symm j)) ∈ C := (hp _).mpr (by simp)
      simpa only [Equiv.symm_apply_apply] using hz ⟨_,hx⟩
    · exact fun hz x => hz ⟨_,(hp x.val).mp x.property⟩
  have s := Equiv.sum_comp p (fun i => if ∀ x : C, x.val i = 0 then (1 : ℕ) else 0)
  simp only [e, ← card_filter] at s
  exact s.symm

open scoped Classical in
theorem pull_extension_iff (p : Equiv.Perm (Fin 32))
    (hp : ∀ w, w ∈ C ↔ pull p w ∈ D) (w : Fin 32 → ZMod 2) :
    w ∈ extension C ↔ pull p w ∈ extension D := by
  constructor
  · intro hw
    obtain ⟨x,a,rfl⟩ := (mem_extension_iff C w).mp hw
    exact (mem_extension_iff D _).mpr ⟨⟨_,(hp x.val).mp x.property⟩, a, rfl⟩
  · intro hw
    obtain ⟨x,a,hx⟩ := (mem_extension_iff D _).mp hw
    have h : (pull p).symm x.val ∈ C := (hp _).mpr (by
      rw [LinearEquiv.apply_symm_apply]
      exact x.property)
    refine (mem_extension_iff C w).mpr ⟨⟨_,h⟩,a,?_⟩
    apply (pull p).injective
    change pull p ((pull p).symm x.val + a • ones) = _
    rw [map_add,LinearEquiv.apply_symm_apply]
    exact hx

theorem Equivalent.extension (h : Equivalent C D) : Equivalent (extension C) (extension D) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,pull_extension_iff p hp⟩

theorem Equivalent.parents (h : Equivalent E E')
    (he : IsComplement D E) (he' : IsComplement D' E') : Equivalent D D' := by
  rw [← he.2, ← he'.2]
  exact h.extension

open scoped Classical in
theorem mem_map_pull (p : Equiv.Perm (Fin 32)) (C : Space 32) (w : Fin 32 → ZMod 2) :
    w ∈ C ↔ pull p w ∈ C.map (pull p).toLinearMap := by
  constructor
  · exact fun hw => ⟨w,hw,rfl⟩
  · rintro ⟨x,hx,he⟩
    exact (pull p).injective he ▸ hx

open scoped Classical in
theorem IsComplement.map (he : IsComplement D E) (p : Equiv.Perm (Fin 32))
    (hp : ∀ w, w ∈ D ↔ pull p w ∈ D') :
    IsComplement D' (E.map (pull p).toLinearMap) := by
  constructor
  · apply (disjoint_line_iff _).mpr
    intro h
    exact he.avoids ((mem_map_pull p E ones).mpr h)
  · have h := pull_extension_iff p (mem_map_pull p E)
    rw [he.2] at h
    ext w
    simpa only [LinearEquiv.apply_symm_apply] using
      (h ((pull p).symm w)).symm.trans (hp _)

theorem Equivalent.transport (h : Equivalent D D') (he : IsComplement D E) :
    ∃ E', IsComplement D' E' ∧ Equivalent E E' := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_,he.map p hp,p,mem_map_pull p E⟩

end
end LeanPool.ShortBinaryCodes.General.Sharp32
