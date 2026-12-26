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

public import LeanPool.ShortBinaryCodes.Aut32Moves
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-! Count the group by the image of an unordered pair. Each possible
image has as many preimages as the setwise stabilizer, which in turn
injects into the possible images of the third point. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Group32
open Sep32 Finset

/-- Unordered pairs of distinct positions. -/
private abbrev Pairs := ↥((univ : Finset I).powersetCard 2)
/-- Code automorphisms preserving the distinguished unordered pair. -/
private abbrev Stabilizer (D : Space 32) := {p : P // p ∈ isometries D ∧ PairFix p}

/-- Image of the distinguished unordered pair under a permutation. -/
private def imagePair (p : P) : Pairs :=
  ⟨{p 0,p 1},mem_powersetCard.mpr ⟨subset_univ _,card_pair (p.injective.ne (by decide))⟩⟩

private theorem restore (p q : P) (h : imagePair p = imagePair q) :
    PairFix (p⁻¹*q) := by
  have e : ({q 0,q 1} : Finset I) = {p 0,p 1} := congrArg Subtype.val h.symm
  have a : q 0 ∈ ({p 0,p 1} : Finset I) := by rw [← e]; simp
  have b : q 1 ∈ ({p 0,p 1} : Finset I) := by rw [← e]; simp
  have ne : q 0 ≠ q 1 := q.injective.ne (by decide)
  simp only [mem_insert,mem_singleton] at a b
  rcases a with a|a <;> rcases b with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact Or.inl ⟨p.symm_apply_eq.mpr a,p.symm_apply_eq.mpr b⟩
  · exact Or.inr ⟨p.symm_apply_eq.mpr a,p.symm_apply_eq.mpr b⟩
  · exact (ne (a.trans b.symm)).elim

private theorem invariant (p q : P) (hq : PairFix q) : imagePair (p*q) = imagePair p := by
  apply Subtype.ext
  change ({(p*q) 0,(p*q) 1} : Finset I) = {p 0,p 1}
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  rcases hq with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  exact pair_comm _ _

private theorem stabilizer_ten (D : Space 32) (hD : D = D3 ∨ D = D5)
    (ten : ∃ s : Finset I, s.card = 10 ∧ ∀ p ∈ isometries D, PairFix p → p 2 ∈ s)
    (rigid : ∀ p ∈ isometries D, PairFix p → p 2 = 2 → p = 1) :
    Nat.card (Stabilizer D) = 10 := by
  apply Nat.le_antisymm
  · obtain ⟨s,n,inside⟩ := ten
    let f : Stabilizer D → s := fun p => ⟨p.val 2,inside _ p.property.1 p.property.2⟩
    have hf : Function.Injective f := by
      intro p q he
      have h : imagePair p.val = imagePair q.val := by
        have hp := invariant 1 _ p.property.2
        have hq := invariant 1 _ q.property.2
        rw [one_mul] at hp hq
        exact hp.trans hq.symm
      apply Subtype.ext
      apply inv_mul_eq_one.mp
      apply rigid _ ((isometries D).mul_mem ((isometries D).inv_mem p.property.1) q.property.1)
        (restore _ _ h)
      exact p.val.symm_apply_eq.mpr (congrArg Subtype.val he.symm)
    exact (Nat.card_le_card_of_injective f hf).trans_eq
      (by rw [Nat.card_eq_fintype_card,Fintype.card_coe,n])
  obtain ⟨f,h,inj⟩ := ten_moves D hD
  let g : Fin 10 → Stabilizer D := fun i => ⟨f i,h i⟩
  have hg : Function.Injective g := by
    intro i j e
    exact inj i j (congrArg (fun p : Stabilizer D => p.val 2) e)
  exact (Nat.card_fin 10).symm.trans_le (Nat.card_le_card_of_injective g hg)

private theorem all_pairs (D : Space 32) (hD : D = D3 ∨ D = D5) (t : Pairs) :
    ∃ g : isometries D, imagePair g.val = t := by
  obtain ⟨x,y,ne,he⟩ := card_eq_two.mp (mem_powersetCard.mp t.property).2
  obtain ⟨p,hp,a,b⟩ := images_pair D hD x y ne
  refine ⟨⟨p,hp⟩,Subtype.ext ?_⟩
  change ({p 0,p 1} : Finset I) = t.val
  rw [a,b,he]

/-- There are 496 images of the unordered pair and precisely ten elements
for each image. The hypotheses on the stabilizer are supplied by the link
invariant at the two representatives. -/
theorem exact_size (D : Space 32) (hD : D = D3 ∨ D = D5)
    (ten : ∃ s : Finset (Fin 32), s.card = 10 ∧ ∀ p ∈ isometries D, PairFix p → p 2 ∈ s)
    (rigid : ∀ p ∈ isometries D, PairFix p → p 2 = 2 → p = 1) :
    Nat.card (isometries D) = 4960 := by
  let r (s : Pairs) := Classical.choose (all_pairs D hD s)
  have hr (s : Pairs) : imagePair (r s).val = s := Classical.choose_spec (all_pairs D hD s)
  let f : Pairs × Stabilizer D → isometries D := fun t =>
    ⟨(r t.1).val * t.2.val,(isometries D).mul_mem (r t.1).property t.2.property.1⟩
  have proj (t : Pairs × Stabilizer D) : imagePair (f t).val = t.1 :=
    (invariant _ _ t.2.property.2).trans (hr t.1)
  have inj : Function.Injective f := by
    rintro ⟨s,p⟩ ⟨t,q⟩ eq
    have et : s = t := (proj (s,p)).symm.trans
      ((congrArg (fun z : isometries D => imagePair z.val) eq).trans (proj (t,q)))
    subst t
    have hp : (r s).val * p.val = (r s).val * q.val := congrArg Subtype.val eq
    rw [show p = q from Subtype.ext (mul_left_cancel hp)]
  have sur : Function.Surjective f := by
    intro p
    let t := imagePair p.val
    have mem := (isometries D).mul_mem ((isometries D).inv_mem (r t).property) p.property
    have fix := restore (r t).val p.val (hr t)
    exact ⟨(t,⟨_,mem,fix⟩),Subtype.ext (mul_inv_cancel_left (r t).val p.val)⟩
  have count : Nat.card Pairs = 496 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩), Nat.card_prod,count,
    stabilizer_ten D hD ten rigid]

end LeanPool.ShortBinaryCodes.General.Group32
