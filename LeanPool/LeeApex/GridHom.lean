/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Grid
public import LeanPool.LeeApex.Rigidity

/-! The three centre vertices force the entire image of a homomorphism into one block. -/

@[expose] public section

noncomputable section
open Finset

namespace Apex.Grid

variable {k m r : ℕ} {p q : Param k m} {f : Fin 9 → Fin (order k m)}
  {e d : Finset (Fin 9)} {u v : Fin 9}

open scoped Classical in
private theorem shared_index (he : block p = e.image f) (hd : block q = d.image f)
    (hu : u ∈ e) (hu' : u ∈ d) : ∃ i, point p i = f u ∧ point q i = f u := by
  have h₁ : f u ∈ block p := he.symm ▸ mem_image_of_mem f hu
  have h₂ : f u ∈ block q := hd.symm ▸ mem_image_of_mem f hu'
  obtain ⟨i, _, hi⟩ := mem_image.mp h₁
  obtain ⟨j, _, hj⟩ := mem_image.mp h₂
  obtain rfl := eq_index (hi.trans hj.symm)
  exact ⟨i, hi, hj⟩

open scoped Classical in
private theorem distinct_indices {i j : Fin 4} (he : block p = e.image f) (hc : e.card = 4)
    (hi : point p i = f u) (hj : point p j = f v)
    (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) : i ≠ j := by
  have hinj : Set.InjOn f ↑e := card_image_iff.mp (by rw [← he, block_card, hc])
  rintro rfl
  exact hne (hinj hu hv (hi.symm.trans hj))

open scoped Classical in
private theorem one_block (hf : Hom (graph k m r) f) :
    ∃ b ∈ graph k m r, ∀ u, f u ∈ b := by
  obtain ⟨p, hp, he⟩ := mem_image.mp (hf {0, 1, 3, 4} (by decide))
  obtain ⟨q, hq, hd⟩ := mem_image.mp (hf {0, 2, 5, 6} (by decide))
  obtain ⟨s, hs, hc⟩ := mem_image.mp (hf {1, 2, 7, 8} (by decide))
  obtain ⟨i, hpi, hqi⟩ := shared_index (u := 0) he hd (by decide) (by decide)
  obtain ⟨j, hpj, hsj⟩ := shared_index (u := 1) he hc (by decide) (by decide)
  obtain ⟨l, hql, hsl⟩ := shared_index (u := 2) hd hc (by decide) (by decide)
  have hij := distinct_indices he (by decide) hpi hpj (by decide) (by decide) (by decide)
  have hil := distinct_indices hd (by decide) hqi hql (by decide) (by decide) (by decide)
  have hjl := distinct_indices hc (by decide) hsj hsl (by decide) (by decide) (by decide)
  obtain ⟨rfl, rfl⟩ := rigid hp hq hs hij hil hjl
    (hpi.trans hqi.symm) (hpj.trans hsj.symm) (hql.trans hsl.symm)
  refine ⟨block p, mem_image_of_mem block hp, fun u => ?_⟩
  have cover : ∀ v : Fin 9, v ∈ ({0, 1, 3, 4} : Finset (Fin 9)) ∨
      v ∈ ({0, 2, 5, 6} : Finset (Fin 9)) ∨ v ∈ ({1, 2, 7, 8} : Finset (Fin 9)) := by decide
  rcases cover u with h | h | h
  · rw [he]
    exact mem_image_of_mem f h
  · rw [hd]
    exact mem_image_of_mem f h
  · rw [hc]
    exact mem_image_of_mem f h

open scoped Classical in
theorem hom_upper (k m r : ℕ) : homCount (graph k m r) ≤ (graph k m r).card * 4 ^ 9 := by
  let maps (b : Finset (Fin (order k m))) :=
    (univ : Finset (Fin 9 → b)).image fun g i => (g i).val
  calc
    _ ≤ ((graph k m r).biUnion maps).card := by
      apply card_le_card
      intro f hf
      obtain ⟨b, hb, hr⟩ := one_block (mem_filter.mp hf).2
      refine mem_biUnion.mpr ⟨b, hb, ?_⟩
      exact mem_image.mpr ⟨fun i => ⟨f i, hr i⟩, mem_univ _, rfl⟩
    _ ≤ ∑ b ∈ graph k m r, (maps b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ graph k m r, 4 ^ 9 := by
      refine sum_le_sum fun b hb => card_image_le.trans ?_
      rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, uniform k m r b hb]
    _ = _ := by rw [sum_const, smul_eq_mul]

end Apex.Grid
