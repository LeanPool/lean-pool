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

public import LeanPool.ShortBinaryCodes.ClassSize32

/-! Transfer of permutation group orders from the two representatives.
The orbit count uses actual subspaces in a fixed parent. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Group32
open Sharp32 Sep32
noncomputable section

/-- Number of coordinate permutations preserving the code, including all positions. -/
def order (C : Space 32) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin 32) //
    ∀ w : Fin 32 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ C}

theorem order_isometries (C : Space 32) : order C = Nat.card (isometries C) := rfl

/-- Permutations carrying the given code onto itself. -/
private abbrev Aut (C : Space 32) := {p : P // Carries C C p}

/-- Coordinate conjugation preserves the number of automorphisms. -/
theorem order_congr {C E : Space 32} (h : Equivalent C E) : order C = order E := by
  obtain ⟨p,hp⟩ := h
  have t : Carries C E p := hp
  let e : Aut C ≃ Aut E := {
    toFun := fun a => ⟨_, (t.symm.trans a.property).trans t⟩
    invFun := fun b => ⟨_, (t.trans b.property).trans t.symm⟩
    left_inv := by
      intro a
      apply Subtype.ext
      change p * (p⁻¹ * a.val * p) * p⁻¹ = a.val
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one]
    right_inv := by
      intro b
      apply Subtype.ext
      change p⁻¹ * (p * b.val * p⁻¹) * p = b.val
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one] }
  exact Nat.card_congr e

theorem parent_order (h3 : Nat.card (Sep32.isometries Sep32.D3) = 4960)
    (h5 : Nat.card (Sep32.isometries Sep32.D5) = 4960)
    (D : Space 32) (hd : Sharp32.ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) : order D = 4960 := by
  rcases parent_exhaustion D hd hk with h|h
  · exact (order_congr h).trans h3
  · exact (order_congr h).trans h5

private theorem unique_target {C E F : Space 32} {p : P}
    (h : Carries C E p) (k : Carries C F p) : E = F := by
  ext w
  simpa only [Equiv.symm_apply_apply] using
    (h (fun i => w (p.symm i))).symm.trans (k _)

private theorem inside_parent {C D E : Space 32} {p : P}
    (hc : IsComplement D C) (he : IsComplement D E) (h : Carries C E p) :
    Carries D D p := by
  have t : Carries (extension C) (extension E) p :=
    pull_extension_iff (C := C) (D := E) p h
  rw [hc.2, he.2] at t
  exact t

/-- Every permutation between two complements preserves their common extension.
Choosing one such permutation for each target identifies the whole fiber with
the automorphisms of the source. No dimension or weight hypotheses are needed. -/
theorem order_orbit {D C : Space 32} (hc : IsComplement D C) :
    order D = Nat.card {E : Space 32 // IsComplement D E ∧ Equivalent E C} * order C := by
  let O := {E : Space 32 // IsComplement D E ∧ Equivalent E C}
  let g (X : O) : P := Classical.choose X.property.2.symm
  have hg (X : O) : Carries C X.val (g X) := Classical.choose_spec X.property.2.symm
  let f : O × Aut C → Aut D := fun x =>
    ⟨_, inside_parent hc x.1.property.1 (x.2.property.trans (hg x.1))⟩
  have hinj : Function.Injective f := by
    rintro ⟨X,a⟩ ⟨Y,b⟩ eq
    have he : a.val * g X = b.val * g Y := congrArg Subtype.val eq
    have hx := a.property.trans (hg X)
    rw [he] at hx
    have hxy : X = Y := Subtype.ext (unique_target hx (b.property.trans (hg Y)))
    subst Y
    have hab : a = b := Subtype.ext (mul_right_cancel he)
    rw [hab]
  have hsurj : Function.Surjective f := by
    intro p
    let E := C.map (pull p.val).toLinearMap
    have he : IsComplement D E := hc.map p.val p.property
    have ht : Equivalent C E := ⟨p.val, mem_map_pull p.val C⟩
    let X : O := ⟨E, he, ht.symm⟩
    have hp : Carries C X.val p.val := mem_map_pull p.val C
    refine ⟨(X, ⟨_, hp.trans (hg X).symm⟩), Subtype.ext ?_⟩
    change p.val * (g X)⁻¹ * g X = p.val
    rw [mul_assoc, inv_mul_cancel, mul_one]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm).trans (Nat.card_prod _ _)

theorem complement_order (h3 : Nat.card (Sep32.isometries Sep32.D3) = 4960)
    (h5 : Nat.card (Sep32.isometries Sep32.D5) = 4960)
    (C : Space 32) (hc : Sharp32.Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    order C = if Sharp32.zeros C = 0 then 5 else 155 := by
  obtain ⟨hd, kd⟩ := extension_spec C hc hk
  have he := own_complement C hc
  have h := order_orbit he
  rw [parent_order h3 h5 _ hd kd, class_size _ hd kd C he] at h
  by_cases hz : zeros C = 0
  · rw [ite_eq_left hz] at h ⊢
    omega
  rw [ite_eq_right hz] at h ⊢
  omega

end
end LeanPool.ShortBinaryCodes.General.Group32
