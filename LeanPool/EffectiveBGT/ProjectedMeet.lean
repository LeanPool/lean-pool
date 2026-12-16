/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ProjectedPool

/-! A collision of two sets in the orbit, followed by cancellation
on the prescribed region. Global cancellation of permutations at a
single point would be invalid. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise


variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A : Finset G}
  [Fintype (Window L A)] {h : L.Covered K A} {S T E F : Finset (Perm (Window L A))}
  {a x y z : Perm (Window L A)} {k i j l m n r : ℕ}

omit [Fintype (Window L A)] in
theorem site_meet (inc : E ⊆ F) (left : ∀ p ∈ E, a * p ∈ F)
    (size : (sites h F).card < 2 * (sites h E).card) :
    ∃ y ∈ E, ∃ z ∈ E, atId h (a * y) = atId h z := by
  let X := (sites h E).image a
  have sz : X.card = (sites h E).card := card_image_of_injective _ a.injective
  have sub : sites h E ∪ X ⊆ sites h F := by
    intro w hw
    rcases mem_union.mp hw with b|b
    · exact image_mono _ inc b
    obtain ⟨t, ht, rfl⟩ := mem_image.mp b
    obtain ⟨p, hp, rfl⟩ := mem_sites.mp ht
    exact mem_sites.mpr ⟨_, left p hp, rfl⟩
  have meet : ¬ Disjoint (sites h E) X := by
    intro d
    have le := card_le_card sub
    rw [card_union_of_disjoint d, sz, ← two_mul] at le
    exact size.not_ge le
  obtain ⟨w, hw, u⟩ := not_disjoint_iff.mp meet
  obtain ⟨z, hz, rfl⟩ := mem_sites.mp hw
  obtain ⟨v, hv, eq⟩ := mem_image.mp u
  obtain ⟨y, hy, rfl⟩ := mem_sites.mp hv
  exact ⟨y, hy, z, hz, congrArg Subtype.val eq⟩

theorem pool_meet (s : Alphabet S) (t : Alphabet T) (ij : i ≤ j)
    (size : (sites h (Pool S T j (l + n) r)).card < 2 * (sites h (Pool S T i n r)).card)
    (ha : a ∈ (spin S T j) ^ l) :
    ∃ y ∈ Pool S T i n r, ∃ z ∈ Pool S T i n r, atId h (a * y) = atId h z := by
  apply site_meet (pool_mono s t ij (Nat.le_add_left _ _) le_rfl) _ size
  intro p hp
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hp
  rw [← mul_assoc]
  exact mul_mem_mul (mem_power ha (spin_pow s t ij le_rfl hu)) hv

omit [DecidableEq G] [Fintype (Window L A)] in
theorem agree_right (p : Acts h a 4 38) (q : Acts h y 4 38) (w : Acts h z 4 38)
    (r : Acts h x 4 38) (e : atId h (a * y) = atId h z) :
    Acts h (z * y⁻¹ * x) 12 22 ∧ atId h (a * x) = atId h (z * y⁻¹ * x) := by
  have qi := q.inv (by decide) (r := 34) (by decide) (by decide)
  have f : Acts h (z * y⁻¹) 8 30 := w.mul qi (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine ⟨f.mul r (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  have m : Acts h (a * y) 8 30 := p.mul q (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have l := m.pair qi.loc (by decide) (by decide)
  rw [mul_inv_cancel_right, e] at l
  have b := L.unique l (w.pair qi.loc (by decide) (by decide))
  exact (p.total r.loc (by decide) (by decide)).trans
    (by rw [b, f.total r.loc (by decide) (by decide)])

theorem pool_form (s : Alphabet S) (t : Alphabet T)
    (hy : y ∈ Pool S T i n r) (hz : z ∈ Pool S T i n r) :
    ∃ u ∈ (spin S T i) ^ n, ∃ v ∈ S ^ (r + r), ∃ w ∈ (spin S T i) ^ n, z * y⁻¹ = u * v * w := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hy
  obtain ⟨u, hu, c, hc, rfl⟩ := mem_mul.mp hz
  exact ⟨u, hu, c * b⁻¹, mem_power hc (inv_power s.inv hb), a⁻¹,
    inv_power (spin_alpha s t i).inv ha, by group⟩

end BGT.Root
