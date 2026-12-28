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

public import LeanPool.ShortBinaryCodes.Pad31Equiv
public import LeanPool.ShortBinaryCodes.ClassSize32
import Mathlib.Tactic.Choose

/-! The extremal three-weight codes of length 31 correspond to the
two length-32 classes with one identically zero coordinate. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pad31
open Sharp32
noncomputable section

theorem parent_criterion (C E : Space 31)
    (hc : Allowed31 C) (kc : Module.finrank (ZMod 2) C = 10)
    (he : Allowed31 E) (ke : Module.finrank (ZMod 2) E = 10) :
    Equivalent31 C E ↔ Equivalent (extension (pad C)) (extension (pad E)) := by
  have z := (zero_count C hc kc).2.trans (zero_count E he ke).2.symm
  rw [equivalent_pad,equivalence_criterion _ _ ((allowed_pad C).mpr hc)
    ((finrank_pad C).trans kc) ((allowed_pad E).mpr he) ((finrank_pad E).trans ke)]
  exact and_iff_left z

theorem complement_class_size (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {E : Space 32 // IsComplement (extension (pad C)) E ∧ Equivalent E (pad C)} = 32 := by
  have hp := parent C hc hk
  rw [class_size _ hp.1 hp.2 _ (own_complement _ ((allowed_pad C).mpr hc)),
      (zero_count C hc hk).2]
  decide

/-- Select the two odd indices in the list of four length-32 representatives. -/
private def oddIndex (i : Fin 2) : Fin 4 := ⟨2*i.val+1, by omega⟩

private theorem oddIndex_injective : Function.Injective oddIndex := by
  intro i j h
  have e := congrArg Fin.val h
  change 2*i.val+1 = 2*j.val+1 at e
  apply Fin.ext
  omega

private theorem oddIndex_surj (j : Fin 4) (hj : j.val % 2 = 1) :
    ∃ i : Fin 2, oddIndex i = j := by
  refine ⟨⟨j.val / 2,by omega⟩,Fin.ext ?_⟩
  change 2 * (j.val / 2) + 1 = j.val
  omega

theorem two_classes :
    ∃ R : Fin 2 → Space 31,
      (∀ i, Allowed31 (R i) ∧ Module.finrank (ZMod 2) (R i) = 10) ∧
      (∀ i j, Equivalent31 (R i) (R j) → i = j) ∧
      ∀ C : Space 31, Allowed31 C → Module.finrank (ZMod 2) C = 10 →
        ∃! i, Equivalent31 C (R i) := by
  obtain ⟨S,spec,sep,cover⟩ := Sharp32.four_classes
  have ex (i : Fin 2) : ∃ A : Space 31, Equivalent (pad A) (S (oddIndex i)) := by
    apply exists_unpad
    rw [(spec _).2.2]
    change 0 < (2*i.val+1)%2
    omega
  choose R hr using ex
  have valid (i : Fin 2) : Allowed31 (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 := by
    obtain ⟨a,k,_⟩ := spec (oddIndex i)
    refine ⟨(allowed_pad _).mp ((hr i).symm.allowed a),?_⟩
    rw [← finrank_pad]
    exact (hr i).finrank.trans k
  have unique (i j : Fin 2) (h : Equivalent31 (R i) (R j)) : i = j := by
    have eq := (equivalent_pad _ _).mp h
    exact oddIndex_injective (sep _ _ ((hr i).symm.trans (eq.trans (hr j))))
  refine ⟨R,valid,unique,?_⟩
  intro C hc hk
  obtain ⟨j,hj,_⟩ := cover (pad C) ((allowed_pad _).mpr hc) ((finrank_pad C).trans hk)
  have odd : j.val % 2 = 1 :=
    (spec j).2.2.symm.trans (hj.zeros.symm.trans (zero_count C hc hk).2)
  obtain ⟨i,rfl⟩ := oddIndex_surj j odd
  have found : Equivalent31 C (R i) := (equivalent_pad _ _).mpr (hj.trans (hr i).symm)
  exact ⟨i,found,fun k h => unique k i (h.symm.trans found)⟩

theorem optimal :
    (∀ C : Space 31, Allowed31 C → Module.finrank (ZMod 2) C ≤ 10) ∧
    ∃ C : Space 31, Allowed31 C ∧ Module.finrank (ZMod 2) C = 10 ∧
      countAt31 C 12 = 310 ∧ countAt31 C 16 = 527 ∧ countAt31 C 20 = 186 := by
  obtain ⟨R,h,_,_⟩ := two_classes
  exact ⟨upper,R 0,(h 0).1,(h 0).2,spectrum _ (h 0).1 (h 0).2⟩

open scoped Classical in
/-- Count actual coordinate permutations. -/
def order31 (C : Space 31) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin 31) //
    ∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ C}

open scoped Classical in
/-- When the original code has full support, every automorphism after
padding fixes the padded coordinate and is the lift of a unique automorphism. -/
theorem automorphisms_pad (C : Space 31)
    (hu : ∀ i : Fin 31, ∃ x : C, x.val i ≠ 0) :
    order31 C = Nat.card {p : Equiv.Perm (Fin 32) //
      ∀ w : Fin 32 → ZMod 2, w ∈ pad C ↔ (fun i => w (p i)) ∈ pad C} := by
  let A := {p : Equiv.Perm (Fin 31) //
    ∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ C}
  let B := {p : Equiv.Perm (Fin 32) //
    ∀ w : Fin 32 → ZMod 2, w ∈ pad C ↔ (fun i => w (p i)) ∈ pad C}
  let g : A → B := fun p => ⟨liftPerm p.val,(lift_iff C C p.val).mpr p.property⟩
  have inj : Function.Injective g := by
    intro p q h
    exact Subtype.ext (lift_injective (congrArg (fun b : B => b.val) h))
  have sur : Function.Surjective g := by
    intro q
    have fix : q.val (Fin.last 31) = Fin.last 31 := by
      by_contra h
      obtain ⟨i,hi⟩ := Fin.exists_castSucc_eq.mpr h
      obtain ⟨x,hx⟩ := hu i
      have z : padWord x.val (q.val (Fin.last 31)) = 0 :=
        zero_last C ⟨_,(q.property (padWord x.val)).mp (padEquiv C x).property⟩
      rw [← hi,pad_cast] at z
      exact hx z
    obtain ⟨p,hp⟩ := exists_lift q.val fix
    have a := q.property
    rw [← hp] at a
    exact ⟨⟨p,(lift_iff C C p).mp a⟩,Subtype.ext hp⟩
  exact Nat.card_congr (Equiv.ofBijective g ⟨inj,sur⟩)

end
end LeanPool.ShortBinaryCodes.General.Pad31
