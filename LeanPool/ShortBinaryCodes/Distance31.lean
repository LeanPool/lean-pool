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

public import LeanPool.ShortBinaryCodes.Force31
public import LeanPool.ShortBinaryCodes.Pad31
public import LeanPool.ShortBinaryCodes.All32

/-!
A sharp shortening correspondence with one prescribed coordinate.
The two domains quantify over *all* binary linear codes with the stated
parameters. No parity, full-support or automorphism condition is imposed.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Distance31
open Sharp32 Pad31
noncomputable section

open scoped Classical in
/-- Every nonzero codeword has Hamming weight at least twelve. -/
def far {n : ℕ} (C : Space n) : Prop :=
  ∀ x : C, x ≠ 0 → 12 ≤ wt x.val

theorem allowed_far {C : Space 31} (h : Allowed31 C) : far C := by
  intro x hx
  rcases h x hx with e | e | e <;> omega

theorem pad_far {C : Space 31} (h : far C) : far (pad C) := by
  intro y
  obtain ⟨x,rfl⟩ := (padEquiv C).surjective y
  intro hx
  rw [padEquiv_val,weight_pad]
  exact h x (fun t => hx (by rw [t, map_zero]))

open scoped Classical in
theorem upper (C : Space 31) (hd : far C) :
    Module.finrank (ZMod 2) C ≤ 10 := by
  have k := Parent32.optimal_parents.1 (pad C) (pad_far hd)
  rw [finrank_pad] at k
  by_contra! high
  have h := (Parent32.forced (pad C) (pad_far hd)
    ((finrank_pad C).trans (by omega))).1
  exact one_ne_zero (show (1 : ZMod 2) = 0 from ((mem_pad C _).mp h).2)

theorem optimal :
    (∀ C : Space 31, far C → Module.finrank (ZMod 2) C ≤ 10) ∧
    ∃ R : Fin 2 → Space 31,
        (∀ i, far (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 ∧
          countAt31 (R i) 12 = 310 ∧ countAt31 (R i) 16 = 527 ∧ countAt31 (R i) 20 = 186) ∧
        (∀ i j, Equivalent31 (R i) (R j) → i = j) ∧
        ∀ C : Space 31, far C → Module.finrank (ZMod 2) C = 10 →
          ∃! i, Equivalent31 C (R i) := by
  obtain ⟨R,spec,sep,cover⟩ := two_classes
  refine ⟨upper,R,?_,sep,fun C hd hk => cover C (Base31.forced C hd hk) hk⟩
  exact fun i => ⟨allowed_far (spec i).1,(spec i).2,spectrum _ (spec i).1 (spec i).2⟩

/-- Restrict to words vanishing at the last position, then erase that position. -/
def shorten (D : Space 32) : Space 31 := D.comap padWord

open scoped Classical in
theorem pad_shorten (D : Space 32) (y : Fin 32 → ZMod 2) :
    y ∈ pad (shorten D) ↔ y ∈ D ∧ y (Fin.last 31) = 0 := by
  rw [mem_pad]
  change (padWord (fun i => y i.castSucc) ∈ D ∧ _) ↔ _
  constructor
  · rintro ⟨h,hz⟩
    rw [pad_init _ hz] at h
    exact ⟨h,hz⟩
  · rintro ⟨h,hz⟩
    exact ⟨by rw [pad_init _ hz]; exact h,hz⟩

open scoped Classical in
theorem shorten_extend (C : Space 31) :
    shorten (extension (pad C)) = C := by
  ext w
  change padWord w ∈ extension (pad C) ↔ w ∈ C
  constructor
  · intro h
    obtain ⟨x,a,e⟩ := (mem_extension_iff _ _).mp h
    have z := congrFun e (Fin.last 31)
    have ha : a = 0 := by
      simpa only [Pi.add_apply,zero_last,Pi.smul_apply,ones,smul_eq_mul,
        mul_one,zero_add,pad_last] using z
    rw [ha,zero_smul,add_zero] at e
    have t : padWord w ∈ pad C := e ▸ x.property
    simpa only [pad_cast] using ((mem_pad C _).mp t).1
  · intro hw
    exact le_extension (pad C) (show padWord w ∈ pad C from ⟨⟨w,hw⟩,rfl⟩)

open scoped Classical in
theorem complement (D : Space 32) (h : ones ∈ D) :
    IsComplement D (pad (shorten D)) := by
  let a := Fin.last 31
  have e : pad (shorten D) = graph D (coordinate D a) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨t,z⟩ := (pad_shorten D x).mp hx
      refine ⟨⟨x,t⟩,?_⟩
      change x + x (Fin.last 31) • ones = x
      rw [z,zero_smul,add_zero]
    · exact fun x hx => (pad_shorten D x).mpr
        ⟨(coordinate_complement D h a).le hx, graph_coordinate_zero D a ⟨x,hx⟩⟩
  rw [e]
  exact coordinate_complement D h a

theorem extend_shorten (D : Space 32) (hd : far D)
    (hk : Module.finrank (ZMod 2) D = 11) : extension (pad (shorten D)) = D :=
  (complement D (Parent32.forced D hd hk).1).2

theorem shorten_optimal (D : Space 32) (hd : far D)
    (hk : Module.finrank (ZMod 2) D = 11) :
    far (shorten D) ∧ Module.finrank (ZMod 2) (shorten D) = 10 := by
  have h := Parent32.forced D hd hk
  obtain ⟨a,b⟩ := complement_spec D h hk _ (complement D h.1)
  exact ⟨allowed_far ((allowed_pad _).mp a),(finrank_pad _).symm.trans b⟩

theorem extend_optimal (C : Space 31) (hd : far C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    far (extension (pad C)) ∧ Module.finrank (ZMod 2) (extension (pad C)) = 11 := by
  have h := parent C (Base31.forced C hd hk) hk
  exact ⟨Parent32.distance _ h.1,h.2⟩

theorem unique_extension (C : Space 31) (hd : far C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ∃! D : Space 32, far D ∧ Module.finrank (ZMod 2) D = 11 ∧ pad C ≤ D := by
  obtain ⟨d,k⟩ := extend_optimal C hd hk
  refine ⟨extension (pad C),⟨d,k,le_extension _⟩,?_⟩
  rintro D ⟨hd',hk',inc⟩
  have g : extension (pad C) ≤ D := sup_le inc
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Parent32.forced D hd' hk').1))
  exact (Submodule.eq_of_le_of_finrank_eq g (k.trans hk'.symm)).symm

/-- A bijection of labelled subspaces, before taking any permutation quotient. -/
def codeEquiv :
    {C : Space 31 // far C ∧ Module.finrank (ZMod 2) C = 10} ≃
    {D : Space 32 // far D ∧ Module.finrank (ZMod 2) D = 11} where
  toFun C := ⟨extension (pad C.val),extend_optimal C.val C.property.1 C.property.2⟩
  invFun D := ⟨shorten D.val,shorten_optimal D.val D.property.1 D.property.2⟩
  left_inv C := Subtype.ext (shorten_extend C.val)
  right_inv D := Subtype.ext (extend_shorten D.val D.property.1 D.property.2)

theorem labelled_bijection :
    ∃ e : {C : Space 31 // far C ∧ Module.finrank (ZMod 2) C = 10} ≃
      {D : Space 32 // far D ∧ Module.finrank (ZMod 2) D = 11},
      (∀ C, (e C).val = extension (pad C.val)) ∧
      (∀ D, (e.symm D).val = shorten D.val) :=
  ⟨codeEquiv,fun _ => rfl,fun _ => rfl⟩

end
end LeanPool.ShortBinaryCodes.General.Distance31
