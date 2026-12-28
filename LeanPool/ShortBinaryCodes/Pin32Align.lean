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

public import LeanPool.ShortBinaryCodes.Pin32Base

/-! Alignment of marked positions under arbitrary coordinate permutations.
The permutation convention is pullback, so the target mark j is sent to i. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pin32
open Sharp32
noncomputable section

open scoped Classical in
/-- Equivalence carrying the marked positions to one another by pullback. -/
def aligned (C E : Space 32) (i j : Fin 32) : Prop :=
  ∃ p : Equiv.Perm (Fin 32), p j = i ∧ ∀ w, w ∈ C ↔ pull p w ∈ E

variable {C E D : Space 32} {i j k : Fin 32}

theorem aligned.equivalent (e : aligned C E i j) : Equivalent C E := by
  obtain ⟨p,_,h⟩ := e
  exact ⟨p,h⟩

theorem aligned.refl (C : Space 32) (i : Fin 32) : aligned C C i i :=
  ⟨Equiv.refl _, rfl, fun _ => Iff.rfl⟩

theorem aligned.trans (a : aligned C D i j) (b : aligned D E j k) :
    aligned C E i k := by
  obtain ⟨p,pi,hp⟩ := a
  obtain ⟨q,qj,hq⟩ := b
  exact ⟨q.trans p,(congrArg p qj).trans pi,fun w => (hp w).trans (hq _)⟩

open scoped Classical in
theorem aligned.symm (e : aligned C E i j) : aligned E C j i := by
  obtain ⟨p,hj,hp⟩ := e
  refine ⟨p.symm,?_,fun w => ?_⟩
  · rw [← hj,Equiv.symm_apply_apply]
  · change w ∈ E ↔ (pull p).symm w ∈ C
    rw [hp,LinearEquiv.apply_symm_apply]

open scoped Classical in
theorem same_column (hi : parityAt C i) (hj : parityAt C j) :
    ∀ w ∈ C, w i = w j := by
  intro w hw
  have h := (hi w hw).trans (hj w hw).symm
  exact (by decide : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b) _ _ h

open scoped Classical in
/-- The transposition acts trivially on codewords, even in the repeated case. -/
theorem swap_fixed (hi : parityAt C i) (hj : parityAt C j) :
    ∀ w ∈ C, pull (Equiv.swap i j) w = w := by
  intro w hw
  have eq := same_column hi hj w hw
  funext t
  change w (Equiv.swap i j t) = w t
  by_cases a : t = i
  · rw [a,Equiv.swap_apply_left,eq]
  by_cases b : t = j
  · rw [b,Equiv.swap_apply_right,eq]
  rw [Equiv.swap_apply_of_ne_of_ne a b]

open scoped Classical in
theorem swap_mem_iff (hi : parityAt C i) (hj : parityAt C j) (w : Fin 32 → ZMod 2) :
    w ∈ C ↔ pull (Equiv.swap i j) w ∈ C := by
  constructor
  · intro h
    rwa [swap_fixed hi hj w h]
  · intro h
    have a := swap_fixed hi hj _ h
    have b : pull (Equiv.swap i j) (pull (Equiv.swap i j) w) = w := by
      funext t
      change w (Equiv.swap i j (Equiv.swap i j t)) = w t
      simp
    rw [b] at a
    rwa [a]

open scoped Classical in
theorem parity_pull {p : Equiv.Perm (Fin 32)} (hj : parityAt E j)
    (hp : ∀ w, w ∈ C ↔ pull p w ∈ E) : parityAt C (p j) := by
  intro w hw
  have a := hj (pull p w) ((hp w).mp hw)
  rw [pull_weight] at a
  exact a

open scoped Classical in
/-- Adjust a given equivalence by one transposition of source coordinates. -/
theorem align_swap (hi : parityAt C i) (hj : parityAt E j)
    (p : Equiv.Perm (Fin 32)) (hp : ∀ w, w ∈ C ↔ pull p w ∈ E) :
    (p.trans (Equiv.swap i (p j))) j = i ∧
    (∀ w, w ∈ C ↔ pull (p.trans (Equiv.swap i (p j))) w ∈ E) ∧
    ∀ w ∈ C, pull (p.trans (Equiv.swap i (p j))) w = pull p w := by
  have hj' := parity_pull hj hp
  refine ⟨Equiv.swap_apply_right _ _,fun w => ?_,fun w hw => ?_⟩
  · exact (swap_mem_iff hi hj' w).trans (hp _)
  · exact congrArg (pull p) (swap_fixed hi hj' w hw)

theorem align (hi : parityAt C i) (hj : parityAt E j) (e : Equivalent C E) :
    aligned C E i j := by
  obtain ⟨p,hp⟩ := e
  obtain ⟨a,b,_⟩ := align_swap hi hj p hp
  exact ⟨_,a,b⟩

open scoped Classical in
theorem clear_pull {p : Equiv.Perm (Fin 32)} (h : p j = i) (w : Fin 32 → ZMod 2) :
    clear j (pull p w) = pull p (clear i w) := by
  funext t
  have e : p t = i ↔ t = j := by rw [← h,p.injective.eq_iff]
  change (if t = j then 0 else w (p t)) = (if p t = i then 0 else w (p t))
  simp only [e]

open scoped Classical in
theorem clear_mem_iff {p : Equiv.Perm (Fin 32)} (h : p j = i)
    (hp : ∀ w, w ∈ C ↔ pull p w ∈ E) (w : Fin 32 → ZMod 2) :
    w ∈ C.map (clear i) ↔ pull p w ∈ E.map (clear j) := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨pull p v,(hp v).mp hv,clear_pull h v⟩
  · rintro ⟨v,hv,hw⟩
    let z := (pull p).symm v
    have ez : pull p z = v := (pull p).apply_symm_apply _
    refine ⟨z,(hp z).mpr (show pull p z ∈ E by rw [ez]; exact hv),?_⟩
    apply (pull p).injective
    rwa [← clear_pull h,ez]

open scoped Classical in
theorem align_clear (e : aligned C E i j) :
    aligned (C.map (clear i)) (E.map (clear j)) i j := by
  obtain ⟨p,h,hp⟩ := e
  exact ⟨p,h,clear_mem_iff h hp⟩

/-- Transport the marked code itself, keeping the target image exactly D. -/
theorem align_map_at (h : aligned (C.map (clear i)) D i j) :
    ∃ C' : Space 32, aligned C C' i j ∧ C'.map (clear j) = D := by
  obtain ⟨p,e,hp⟩ := h
  let C' := C.map (pull p).toLinearMap
  have m := mem_map_pull p C
  refine ⟨C',⟨p,e,m⟩,?_⟩
  ext w
  obtain ⟨v,rfl⟩ := (pull p).surjective w
  exact (clear_mem_iff e m v).symm.trans (hp v)

theorem align_map (h : aligned (C.map (clear i)) D i 0) :
    ∃ C' : Space 32, aligned C C' i 0 ∧ C'.map (clear 0) = D :=
  align_map_at h

end
end LeanPool.ShortBinaryCodes.General.Pin32
