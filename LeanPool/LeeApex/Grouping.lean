/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Palette
public import LeanPool.LeeApex.Counterexample
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Bounding the contribution from any group of colours, then averaging over cyclic shifts. -/

@[expose] public section

open Finset
namespace Apex

variable {n h t : ℕ} {K : Type}

open scoped Classical in
private theorem clean_pattern (χ : Colouring n K) {f : Fin 9 ↪ Fin n} {a : Fin n}
    (ha : outside f a) (he : markEdge (f, a) ∈ clean χ) :
    (copiesOf χ f (colours χ f a)).card ≤ 3375 := by
  by_contra! h
  have hm : (f, a) ∈ badMarks χ := mem_filter.mpr ⟨mem_univ _, ha, h⟩
  exact (mem_sdiff.mp he).2 (mem_image_of_mem markEdge hm)

open scoped Classical in
private theorem group_free (χ : Colouring n K) (C : Finset K) (ht : 3375 * C.card ^ 3 < t) :
    ¬ Cone ((clean χ).filter fun e => χ e ∈ C) t := by
  rintro ⟨f, a, hout, he⟩
  have hc (j : Fin t) (i : Fin 3) : colours χ f (a j) i ∈ C :=
    (mem_filter.mp (he (row i) (row_mem i) j)).2
  let pat (j : Fin t) (i : Fin 3) : C := ⟨colours χ f (a j) i, hc j i⟩
  have hsize : (univ : Finset (Fin t)).card ≤ 3375 * (univ.image pat).card := by
    refine card_le_mul_card_image _ _ ?_
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    have hbound := clean_pattern χ (f := f) (a := a j) (fun i => hout i j)
      (mem_filter.mp (he (row 0) (row_mem 0) j)).1
    rw [← card_map (s := univ.filter fun k => pat k = pat j) a]
    refine le_trans (card_le_card ?_) hbound
    intro u hu
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hu
    refine mem_filter.mpr ⟨mem_univ _, fun i => hout i k,?_⟩
    funext i
    exact congrArg Subtype.val (congrFun (mem_filter.mp hk).2 i)
  have hp := (univ.image pat).card_le_univ
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hp
  rw [card_univ, Fintype.card_fin] at hsize
  exact ht.not_ge (hsize.trans (Nat.mul_le_mul_left _ hp))

open scoped Classical in
theorem group_bound [Fintype K] [Nonempty K] (χ : Colouring n K)
    (hh : h ≤ Fintype.card K) (ht : 3375 * h ^ 3 < t) :
    h * (clean χ).card ≤ Fintype.card K * extremal n t := by
  let q := Fintype.card K
  let : NeZero q := ⟨Fintype.card_pos.ne'⟩
  let e : K ≃ Fin q := Fintype.equivFin K
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq
    (show h ≤ (univ : Finset (Fin q)).card by rw [card_univ, Fintype.card_fin]; exact hh)
  let C (j : Fin q) := univ.filter fun c : K => e c + j ∈ S
  have size (j : Fin q) : (C j).card = h := by
    refine Eq.trans (card_equiv (e.trans (Equiv.addRight j)) ?_) hS
    intro c
    simp [C]
  let R (U : Finset (Fin n)) (j : Fin q) := χ U ∈ C j
  have hle : (clean χ).card * h ≤ (univ : Finset (Fin q)).card * extremal n t := by
    refine card_mul_le_card_mul R ?_ ?_
    · intro U _
      refine (Eq.trans (card_equiv (Equiv.addLeft (e (χ U))) ?_) hS).ge
      intro j
      simp [bipartiteAbove, R, C]
    intro j _
    refine card_le_extremal ?_ (group_free χ (C j) (by rwa [size]))
    intro U hu
    exact mem_powersetCard_univ.mp (mem_sdiff.mp (mem_filter.mp hu).1).1
  rwa [Nat.mul_comm, card_univ, Fintype.card_fin] at hle

end Apex
