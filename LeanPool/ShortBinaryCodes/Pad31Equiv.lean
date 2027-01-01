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

public import LeanPool.ShortBinaryCodes.Pad31Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Choose

/-! Permutations that preserve the padded position are precisely lifts.
If the original code has zero positions as well, a swap of two zero
positions restores the marked position without changing a single codeword. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pad31
open Sharp32
noncomputable section

/-- Extend a coordinate permutation by fixing the new last index. -/
def liftIndex (p : Equiv.Perm (Fin 31)) : Fin 32 → Fin 32 :=
  Fin.snoc (α := fun _ => Fin 32) (fun i => (p i).castSucc) (Fin.last 31)

theorem liftIndex_cast (p : Equiv.Perm (Fin 31)) (i : Fin 31) :
    liftIndex p i.castSucc = (p i).castSucc := by simp [liftIndex]

theorem liftIndex_last (p : Equiv.Perm (Fin 31)) :
    liftIndex p (Fin.last 31) = Fin.last 31 := by simp only [liftIndex,Fin.snoc_last]

/-- The permutation of 32 positions obtained by fixing the last position. -/
def liftPerm (p : Equiv.Perm (Fin 31)) : Equiv.Perm (Fin 32) where
  toFun := liftIndex p
  invFun := liftIndex p.symm
  left_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [liftIndex_last,liftIndex_cast,Equiv.symm_apply_apply]
  right_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [liftIndex_last,liftIndex_cast,Equiv.apply_symm_apply]

theorem lift_cast (p : Equiv.Perm (Fin 31)) (i : Fin 31) :
    liftPerm p i.castSucc = (p i).castSucc := liftIndex_cast p i

theorem lift_last (p : Equiv.Perm (Fin 31)) :
    liftPerm p (Fin.last 31) = Fin.last 31 := liftIndex_last p

theorem lift_injective : Function.Injective liftPerm := by
  intro p q h
  apply Equiv.ext
  intro i
  apply Fin.castSucc_inj.mp
  rw [← lift_cast,← lift_cast,h]

theorem exists_lift (q : Equiv.Perm (Fin 32)) (h : q (Fin.last 31) = Fin.last 31) :
    ∃ p : Equiv.Perm (Fin 31), liftPerm p = q := by
  have ex (i : Fin 31) : ∃ j : Fin 31, j.castSucc = q i.castSucc :=
    Fin.exists_castSucc_eq.mpr (fun e => Fin.castSucc_ne_last i (q.injective (e.trans h.symm)))
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j he
    apply Fin.castSucc_inj.mp
    apply q.injective
    rw [← hf,← hf,he]
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨p,Equiv.ext (fun i => ?_)⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (lift_last p).trans h.symm
  · exact (lift_cast p j).trans (hf j)

open scoped Classical in
theorem lift_iff (C E : Space 31) (p : Equiv.Perm (Fin 31)) :
    (∀ w : Fin 32 → ZMod 2, w ∈ pad C ↔ (fun i => w (liftPerm p i)) ∈ pad E) ↔
      ∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ E := by
  constructor
  · intro h w
    have hp := h (padWord w)
    simp only [mem_pad,lift_cast,lift_last,pad_cast,pad_last,eq_self,and_true] at hp
    exact hp
  · intro h w
    simp only [mem_pad,lift_cast,lift_last]
    exact and_congr (h (fun i => w i.castSucc)) Iff.rfl

open scoped Classical in
private theorem swap_zero (C : Space 31) (a : Fin 32)
    (ha : ∀ x : pad C, x.val a = 0) (w : Fin 32 → ZMod 2) :
    w ∈ pad C ↔ (fun i => w (Equiv.swap a (Fin.last 31) i)) ∈ pad C := by
  let s := Equiv.swap a (Fin.last 31)
  have fixed (v : Fin 32 → ZMod 2) (hv : v ∈ pad C) : (fun i => v (s i)) = v := by
    have e : v a = v (Fin.last 31) := (ha ⟨v,hv⟩).trans (zero_last C ⟨v,hv⟩).symm
    funext i
    dsimp only [s]
    rw [Equiv.swap_apply_def]
    split
    next h => rw [h,e]
    next =>
      split
      next h => rw [h,e]
      next => rfl
  change w ∈ pad C ↔ (fun i => w (s i)) ∈ pad C
  constructor
  · intro hw
    rw [fixed w hw]
    exact hw
  · intro hw
    have e := fixed (fun i => w (s i)) hw
    simp only [s,Equiv.swap_apply_self] at e
    change w = (fun i => w (s i)) at e
    rw [e]
    exact hw

open scoped Classical in
/-- No support, weight or dimension hypotheses are needed. -/
theorem equivalent_pad (C E : Space 31) :
    Equivalent31 C E ↔ Equivalent (pad C) (pad E) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨liftPerm p,(lift_iff C E p).mpr hp⟩
  · rintro ⟨q,hq⟩
    let a := q (Fin.last 31)
    have ha (x : pad C) : x.val a = 0 :=
      zero_last E ⟨_,(hq x.val).mp x.property⟩
    let t := q.trans (Equiv.swap a (Fin.last 31))
    have ht (w : Fin 32 → ZMod 2) : w ∈ pad C ↔ (fun i => w (t i)) ∈ pad E :=
      (swap_zero C a ha w).trans (hq _)
    obtain ⟨p,hp⟩ := exists_lift t (Equiv.swap_apply_left _ _)
    rw [← hp] at ht
    exact ⟨p,(lift_iff C E p).mp ht⟩

variable {C E F : Space 31}

theorem Equivalent31.refl (C : Space 31) : Equivalent31 C C :=
  ⟨Equiv.refl _,fun _ => Iff.rfl⟩

theorem Equivalent31.symm (h : Equivalent31 C E) : Equivalent31 E C :=
  (equivalent_pad E C).mpr ((equivalent_pad C E).mp h).symm

theorem Equivalent31.trans (h : Equivalent31 C E) (g : Equivalent31 E F) :
    Equivalent31 C F :=
  (equivalent_pad C F).mpr (((equivalent_pad C E).mp h).trans ((equivalent_pad E F).mp g))

theorem Equivalent31.finrank (h : Equivalent31 C E) :
    Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) E := by
  rw [← finrank_pad C,← finrank_pad E]
  exact ((equivalent_pad C E).mp h).finrank

theorem Equivalent31.allowed (h : Equivalent31 C E) (hc : Allowed31 C) : Allowed31 E :=
  (allowed_pad E).mp (((equivalent_pad C E).mp h).allowed ((allowed_pad C).mpr hc))

open scoped Classical in
theorem pad_comap (D : Space 32) (hd : ∀ y : D, y.val (Fin.last 31) = 0) :
    pad (D.comap padWord) = D := by
  ext w
  rw [mem_pad]
  constructor
  · rintro ⟨h,hz⟩
    change padWord (fun i => w i.castSucc) ∈ D at h
    rw [pad_init w hz] at h
    exact h
  · intro hw
    have hz : w (Fin.last 31) = 0 := hd ⟨w,hw⟩
    refine ⟨?_,hz⟩
    change padWord (fun i => w i.castSucc) ∈ D
    rw [pad_init w hz]
    exact hw

/-- A zero position can be moved to the end, then deleted. -/
theorem exists_unpad (D : Space 32) (hz : 0 < zeros D) :
    ∃ A : Space 31, Equivalent (pad A) D := by
  obtain ⟨i,hi⟩ := (zeros_pos_iff D).mp hz
  let p := Equiv.swap (Fin.last 31) i
  let B := D.map (pull p).toLinearMap
  have e : Equivalent D B := ⟨p,mem_map_pull p D⟩
  have h (x : B) : x.val (Fin.last 31) = 0 := by
    obtain ⟨w,hw,hw'⟩ := x.property
    rw [← hw']
    change w (p (Fin.last 31)) = 0
    rw [show p (Fin.last 31) = i from Equiv.swap_apply_left _ _]
    exact hi ⟨w,hw⟩
  exact ⟨B.comap padWord,by rw [pad_comap B h]; exact e.symm⟩

end
end LeanPool.ShortBinaryCodes.General.Pad31
