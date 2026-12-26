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

public import LeanPool.ShortBinaryCodes.Aut32Transfer
public import LeanPool.ShortBinaryCodes.All32
public import Mathlib.Data.Finite.Perm

/-! Labelled counts via a general double count of permutations with a
chosen orbit representative. The point labels remain fixed. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Group32
open Sharp32 Sep32
noncomputable section

private theorem same_target {C E F : Space 32} {p : P}
    (h : Carries C E p) (k : Carries C F p) : E = F := by
  ext w
  simpa only [Equiv.symm_apply_apply] using
    (h (fun i => w (p.symm i))).symm.trans (k _)

open scoped Classical in
theorem mass {q m : ℕ} (family : Space 32 → Prop) (r : Fin m → Space 32)
    (perm : ∀ i E, Equivalent (r i) E → family E)
    (unique : ∀ i j, Equivalent (r i) (r j) → i = j)
    (covers : ∀ E, family E → ∃ i, Equivalent (r i) E)
    (size : ∀ i, order (r i) = q) :
    Nat.card {C : Space 32 // family C} * q = m * Nat.factorial 32 := by
  let T := {C : Space 32 // family C}
  have rep (x : T) : ∃ i : Fin m, ∃ p : P, Carries (r i) x.val p := covers _ x.property
  let index (x : T) := Classical.choose (rep x)
  let g (x : T) := Classical.choose (Classical.choose_spec (rep x))
  have hg (x : T) : Carries (r (index x)) x.val (g x) :=
    Classical.choose_spec (Classical.choose_spec (rep x))
  let b (i : Fin m) : Fin q ≃ (isometries (r i)) := by
    let : Fintype (isometries (r i)) := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq (show Fintype.card (isometries (r i)) = q by
      rw [← Nat.card_eq_fintype_card]; exact size i)).symm
  let f : T × Fin q → Fin m × P :=
    fun x => (index x.1, (b (index x.1) x.2).val * g x.1)
  have inj : Function.Injective f := by
    rintro ⟨X,i⟩ ⟨Y,j⟩ eq
    have he : index X = index Y := congrArg Prod.fst eq
    have hh : (b (index X) i).val * g X = (b (index Y) j).val * g Y := congrArg Prod.snd eq
    have ha : Carries (r (index X)) X.val ((b (index X) i).val * g X) :=
      Carries.trans (b _ i).property (hg X)
    rw [hh,he] at ha
    have hxy : X = Y := Subtype.ext (same_target ha (Carries.trans (b _ j).property (hg Y)))
    subst Y
    have hij : i = j := (b _).injective (Subtype.ext (mul_right_cancel hh))
    rw [hij]
  have surj : Function.Surjective f := by
    rintro ⟨i,p⟩
    let E := (r i).map (pull p).toLinearMap
    have hp : Carries (r i) E p := mem_map_pull p (r i)
    let X : T := ⟨E,perm i E ⟨p,hp⟩⟩
    have eq := unique i (index X) ⟨_,hp.trans (hg X).symm⟩
    have hp2 : Carries (r (index X)) X.val p := by rw [← eq];exact hp
    let a : isometries (r (index X)) := ⟨_,hp2.trans (hg X).symm⟩
    refine ⟨(X,(b (index X)).symm a),Prod.ext eq.symm ?_⟩
    change (b (index X) ((b (index X)).symm a)).val * g X = p
    rw [Equiv.apply_symm_apply]
    change p * (g X)⁻¹ * g X = p
    rw [mul_assoc,inv_mul_cancel,mul_one]
  have e := Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin,Nat.card_perm,Nat.card_fin] at e
  exact e

open scoped Classical in
theorem labelled_parents
    (ho : ∀ D : Space 32, Parent32.Distance D → Module.finrank (ZMod 2) D = 11 →
      order D = 4960) :
    Nat.card {D : Space 32 // Parent32.Distance D ∧ Module.finrank (ZMod 2) D = 11} *
      4960 = 2 * Nat.factorial 32 := by
  obtain ⟨r,hr,sep,cov⟩ := Parent32.optimal_parents.2
  apply mass _ r _ sep _ (fun i => ho _ (hr i).1 (hr i).2.1)
  · intro i E h
    obtain ⟨p,hp⟩ := h.symm
    refine ⟨?_,h.finrank.symm.trans (hr i).2.1⟩
    intro x hx
    let y : r i := ⟨pull p x.val,(hp _).mp x.property⟩
    have hn : y ≠ 0 := by
      intro he
      apply hx
      apply Subtype.ext
      apply (pull p).injective
      change pull p x.val = pull p 0
      rw [map_zero]
      exact congrArg (fun v : r i => v.val) he
    exact ((hr i).1 y hn).trans_eq (pull_weight p x.val)
  rintro E ⟨h,k⟩
  obtain ⟨i,e,_⟩ := cov E h k
  exact ⟨i,e.symm⟩

open scoped Classical in
theorem labelled_complements
    (ho : ∀ C : Space 32, Allowed C → Module.finrank (ZMod 2) C = 10 →
      order C = if zeros C = 0 then 5 else 155) (z : Fin 2) :
    Nat.card {C : Space 32 // Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧ zeros C = z.val} *
      (if z.val = 0 then 5 else 155) = 2 * Nat.factorial 32 := by
  obtain ⟨r,hr,sep,cov⟩ := four_classes
  let ix (j : Fin 2) : Fin 4 := ⟨2*j.val + z.val,by omega⟩
  have ix_z (j : Fin 2) : zeros (r (ix j)) = z.val := by
    rw [(hr _).2.2]
    simp only [ix]
    omega
  apply mass _ (fun i => r (ix i))
  · intro i E h
    exact ⟨h.allowed (hr _).1, h.finrank.symm.trans (hr _).2.1, h.zeros.symm.trans (ix_z i)⟩
  · intro i j h
    have a := congrArg Fin.val (sep _ _ h)
    simp only [ix] at a
    exact Fin.ext (by omega)
  · rintro E ⟨he,ke,ze⟩
    obtain ⟨i,hi,_⟩ := cov E he ke
    have a := (hi.zeros.symm.trans ze)
    rw [(hr _).2.2] at a
    let j : Fin 2 := ⟨i.val / 2,by omega⟩
    have eq : ix j = i := Fin.ext (by simp only [ix,j];omega)
    exact ⟨j,by rw [eq]; exact hi.symm⟩
  intro i
  rw [ho _ (hr _).1 (hr _).2.1,ix_z]

end
end LeanPool.ShortBinaryCodes.General.Group32
