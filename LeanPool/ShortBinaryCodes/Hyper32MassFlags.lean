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

/-! Count embeddings in either direction by permuting the same flag. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Sharp32 Sep32 Sharp32.Orbit32 Group32
noncomputable section

open scoped Classical in
/-- Ten-dimensional subspaces of D which contain the all-one vector. -/
def Member (D C : Space 32) : Prop :=
  C ≤ D ∧ Module.finrank B C = 10 ∧ ones ∈ C

/-- Subspaces in D equivalent to C by any coordinate permutation. -/
def orbitSize (D C : Space 32) : ℕ :=
  Nat.card {E : Space 32 // Member D E ∧ Equivalent E C}

/-- Distinct supercodes of C equivalent to D, on the given positions. -/
def parentsIn (D C : Space 32) : ℕ :=
  Nat.card {E : Space 32 // Equivalent E D ∧ C ≤ E}

open scoped Classical in
theorem finite_spaces : Finite (Space 32) := by
  refine Finite.of_injective (fun C : Space 32 => fun w : W => decide (w ∈ C)) ?_
  intro C E h
  ext w
  simpa using congrFun h w

theorem carries_unique_image {C E F : Space 32} {p : P}
    (a : Carries C E p) (b : Carries C F p) : E = F := by
  ext w
  simpa only [Equiv.symm_apply_apply] using
    (a (fun i => w (p.symm i))).symm.trans (b _)

open scoped Classical in
private theorem fiber_mass (C : Space 32) (good : Space 32 → Prop)
    (test : P → Prop) (ok : ∀ E p, Carries C E p → (good E ↔ test p)) :
    Nat.card {E : Space 32 // good E ∧ Equivalent E C} * order C =
      Nat.card {p : P // test p} := by
  let O := {E : Space 32 // good E ∧ Equivalent E C}
  let A := {p : P // Carries C C p}
  let g (x : O) := Classical.choose x.property.2.symm
  have hg (x : O) : Carries C x.val (g x) := Classical.choose_spec x.property.2.symm
  let f : O × A → {p : P // test p} := fun x =>
    ⟨_, (ok _ _ (x.2.property.trans (hg x.1))).mp x.1.property.1⟩
  have inj : Function.Injective f := by
    rintro ⟨x,p⟩ ⟨y,q⟩ e
    have h : p.val * g x = q.val * g y := congrArg Subtype.val e
    have hp := p.property.trans (hg x)
    rw [h] at hp
    have eq : x = y := Subtype.ext (carries_unique_image hp (q.property.trans (hg y)))
    subst y
    have pq : p = q := Subtype.ext (mul_right_cancel h)
    rw [pq]
  have onto : Function.Surjective f := by
    intro p
    let E := C.map (pull p.val).toLinearMap
    have he : Carries C E p.val := mem_map_pull p.val C
    let x : O := ⟨E,(ok _ _ he).mpr p.property,Equivalent.symm ⟨_,he⟩⟩
    have hx : Carries C x.val p.val := he
    refine ⟨(x,⟨_,hx.trans (hg x).symm⟩),Subtype.ext ?_⟩
    change p.val * (g x)⁻¹ * g x = p.val
    rw [mul_assoc,inv_mul_cancel,mul_one]
  exact (Nat.card_prod O A).symm.trans (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩))

open scoped Classical in
/-- A permutation taking C into D is equivalent to its inverse taking
D over C. Either count allows all coordinate permutations, so it does
not require transitivity of the stabilizer on embeddings. -/
theorem flag_mass (D C : Space 32) (kc : Module.finrank B C = 10) (ho : ones ∈ C) :
    orbitSize D C * order C = parentsIn D C * order D := by
  let test (p : P) := ∀ w : W, w ∈ C → pull p w ∈ D
  have left : orbitSize D C * order C = Nat.card {p : P // test p} := by
    refine fiber_mass C (Member D) _ ?_
    intro E p h
    have k := (show Equivalent C E from ⟨p,h⟩).finrank
    have one : ones ∈ E := (h ones).mp ho
    refine ⟨fun he w hw => he.1 ((h w).mp hw),fun g => ⟨?_,k.symm.trans kc,one⟩⟩
    intro w hw
    have hc : pull p⁻¹ w ∈ C := (h.symm w).mp hw
    have ht : (fun i => w (p.symm (p i))) ∈ D := g _ hc
    simpa only [Equiv.symm_apply_apply] using ht
  have right : parentsIn D C * order D = Nat.card {p : P // test p⁻¹} := by
    have eq : (fun E => Equivalent E D ∧ C ≤ E) =
        (fun E => C ≤ E ∧ Equivalent E D) := funext fun _ => propext and_comm
    rw [parentsIn,eq]
    refine fiber_mass D (fun E => C ≤ E) _ ?_
    intro E p h
    exact ⟨fun le w hw => (h.symm w).mp (le hw),fun g {_} hw => (h.symm _).mpr (g _ hw)⟩
  let e : {p : P // test p} ≃ {p : P // test p⁻¹} := {
    toFun := fun x => ⟨x.val⁻¹,by rw [inv_inv];exact x.property⟩
    invFun := fun x => ⟨x.val⁻¹,x.property⟩
    left_inv := fun x => Subtype.ext (inv_inv _)
    right_inv := fun x => Subtype.ext (inv_inv _) }
  exact left.trans ((Nat.card_congr e).trans right.symm)

theorem parents_pos {D C : Space 32} (sub : C ≤ D) : 1 ≤ parentsIn D C := by
  let : Finite (Space 32) := finite_spaces
  exact Nat.card_pos_iff.mpr ⟨⟨⟨D,Equivalent.refl D,sub⟩⟩,inferInstance⟩

open scoped Classical in
theorem parents_two {D C : Space 32} (sub : C ≤ D)
    (bad : ∃ p : P, Carries C C p ∧ ¬ Carries D D p) : 2 ≤ parentsIn D C := by
  obtain ⟨p,hc,hd⟩ := bad
  let E := D.map (pull p).toLinearMap
  have h : Carries D E p := mem_map_pull p D
  have le : C ≤ E := by
    intro w hw
    exact (h.symm w).mpr (sub ((hc.symm w).mp hw))
  have ne : D ≠ E := by
    intro e
    apply hd
    rwa [← e] at h
  have p1 := parents_pos sub
  by_contra! hn
  have eq : parentsIn D C = 1 := by omega
  have s := (Nat.card_eq_one_iff_unique.mp eq).1
  exact ne (congrArg Subtype.val (s.elim ⟨D,Equivalent.refl D,sub⟩
    ⟨E,Equivalent.symm ⟨p,h⟩,le⟩))

end
end LeanPool.ShortBinaryCodes.General.Hyper32
