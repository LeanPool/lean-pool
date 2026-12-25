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

public import LeanPool.ShortBinaryCodes.Pad31
public import LeanPool.ShortBinaryCodes.Complete32
public import Mathlib.Data.Finite.Perm

/-! The coordinate automorphism group of each extremal space has order 155.
Count spaces on fixed coordinates, both within an orbit and in total. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pad31
open Sharp32
noncomputable section

theorem automorphisms (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) : order31 C = 155 := by
  have h : order31 C = Group32.order (pad C) :=
    automorphisms_pad C (full_support C hc hk)
  rw [h,Group32.complement_automorphisms _ ((allowed_pad C).mpr hc) ((finrank_pad C).trans hk),
    (zero_count C hc hk).2]
  decide

open scoped Classical in
/-- The given permutation transports membership from the first code to the second. -/
def Carries31 (C E : Space 31) (p : Equiv.Perm (Fin 31)) : Prop :=
  ∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ E

variable {C E F : Space 31} {p q : Equiv.Perm (Fin 31)}

theorem Carries31.trans (h : Carries31 C E p) (g : Carries31 E F q) :
    Carries31 C F (p*q) := fun w => (h w).trans (g _)

open scoped Classical in
theorem Carries31.symm (h : Carries31 C E p) : Carries31 E C p⁻¹ := by
  intro w
  change w ∈ E ↔ (fun i => w (p.symm i)) ∈ C
  simpa only [Equiv.symm_apply_apply] using (h (fun i => w (p.symm i))).symm

theorem Carries31.unique_target (h : Carries31 C E p) (g : Carries31 C F p) : E = F := by
  ext w
  simpa only [Equiv.symm_apply_apply] using
    (h (fun i => w (p.symm i))).symm.trans (g _)

/-- The subgroup of coordinate permutations preserving a length-31 code. -/
def isometries31 (C : Space 31) : Subgroup (Equiv.Perm (Fin 31)) where
  carrier := {p | Carries31 C C p}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun h g => Carries31.trans h g
  inv_mem' := fun h => Carries31.symm h

theorem order_isometries31 (C : Space 31) : order31 C = Nat.card (isometries31 C) := rfl

/-- Precomposition by a permutation as a linear equivalence of binary words. -/
def pull31 (p : Equiv.Perm (Fin 31)) :
    (Fin 31 → ZMod 2) ≃ₗ[ZMod 2] (Fin 31 → ZMod 2) where
  toFun w i := w (p i)
  invFun w i := w (p.symm i)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem carries_map (C : Space 31) (p : Equiv.Perm (Fin 31)) :
    Carries31 C (C.map (pull31 p).toLinearMap) p := by
  intro w
  constructor
  · exact fun hw => ⟨w,hw,rfl⟩
  · rintro ⟨x,hx,he⟩
    exact (pull31 p).injective he ▸ hx

open scoped Classical in
/-- Double-count a labelled space with a choice of an automorphism of
its representative. The same pair is specified by a class and a permutation. -/
theorem mass31 {k m : ℕ} (family : Space 31 → Prop) (r : Fin m → Space 31)
    (perm : ∀ i E, Equivalent31 (r i) E → family E)
    (unique : ∀ i j, Equivalent31 (r i) (r j) → i = j)
    (covers : ∀ E, family E → ∃ i, Equivalent31 (r i) E)
    (size : ∀ i, order31 (r i) = k) :
    Nat.card {C : Space 31 // family C} * k = m * Nat.factorial 31 := by
  let T := {C : Space 31 // family C}
  let P := Equiv.Perm (Fin 31)
  have rep (x : T) : ∃ i : Fin m, ∃ p : P, Carries31 (r i) x.val p := covers _ x.property
  let index (x : T) := Classical.choose (rep x)
  let g (x : T) := Classical.choose (Classical.choose_spec (rep x))
  have hg (x : T) : Carries31 (r (index x)) x.val (g x) :=
    Classical.choose_spec (Classical.choose_spec (rep x))
  let b (i : Fin m) : Fin k ≃ isometries31 (r i) := by
    let : Fintype (isometries31 (r i)) := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq (show Fintype.card (isometries31 (r i)) = k by
      rw [← Nat.card_eq_fintype_card]; exact size i)).symm
  let f : T × Fin k → Fin m × P :=
    fun x => (index x.1,(b (index x.1) x.2).val * g x.1)
  have inj : Function.Injective f := by
    rintro ⟨X,i⟩ ⟨Y,j⟩ eq
    have e : index X = index Y := congrArg Prod.fst eq
    have h : (b (index X) i).val * g X = (b (index Y) j).val * g Y := congrArg Prod.snd eq
    have hx : Carries31 (r (index X)) X.val ((b (index X) i).val * g X) :=
      Carries31.trans (b _ i).property (hg X)
    rw [h,e] at hx
    have hxy : X = Y := Subtype.ext (hx.unique_target (Carries31.trans (b _ j).property (hg Y)))
    subst Y
    have hij : i = j := (b _).injective (Subtype.ext (mul_right_cancel h))
    rw [hij]
  have sur : Function.Surjective f := by
    rintro ⟨i,p⟩
    let E := (r i).map (pull31 p).toLinearMap
    have hp : Carries31 (r i) E p := carries_map (r i) p
    let X : T := ⟨E,perm i E ⟨p,hp⟩⟩
    have e := unique i (index X) ⟨_,hp.trans (hg X).symm⟩
    have hp' : Carries31 (r (index X)) X.val p := by rw [← e]; exact hp
    let a : isometries31 (r (index X)) := ⟨_,hp'.trans (hg X).symm⟩
    refine ⟨(X,(b (index X)).symm a),Prod.ext e.symm ?_⟩
    change (b (index X) ((b (index X)).symm a)).val * g X = p
    rw [Equiv.apply_symm_apply]
    change p * (g X)⁻¹ * g X = p
    rw [mul_assoc,inv_mul_cancel,mul_one]
  have e := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin] at e
  unfold P at e
  rw [Nat.card_perm,Nat.card_fin] at e
  exact e

/-- One orbit of labelled subspaces. -/
theorem class_count (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {E : Space 31 // Equivalent31 C E} * 155 = Nat.factorial 31 := by
  have h := mass31 (Equivalent31 C) (fun _ : Fin 1 => C)
    (fun _ _ e => e) (fun i j _ => Subsingleton.elim i j)
    (fun _ e => ⟨0,e⟩) (fun _ => automorphisms C hc hk)
  exact h.trans (one_mul _)

/-- All extremal three-weight spaces. No quotient by coordinate permutations. -/
theorem labelled_count :
    Nat.card {C : Space 31 // Allowed31 C ∧ Module.finrank (ZMod 2) C = 10} * 155 =
      2 * Nat.factorial 31 := by
  obtain ⟨R,h,sep,cover⟩ := two_classes
  apply mass31 _ R _ sep _ (fun i => automorphisms _ (h i).1 (h i).2)
  · intro i E e
    exact ⟨e.allowed (h i).1,e.finrank.symm.trans (h i).2⟩
  · rintro E ⟨he,ke⟩
    obtain ⟨i,hi,_⟩ := cover E he ke
    exact ⟨i,hi.symm⟩

theorem labelled_count_exact :
    Nat.card {C : Space 31 // Allowed31 C ∧ Module.finrank (ZMod 2) C = 10} =
      2 * Nat.factorial 31 / 155 := by
  rw [← labelled_count,Nat.mul_div_cancel _ (show 0 < 155 by decide)]

end
end LeanPool.ShortBinaryCodes.General.Pad31
