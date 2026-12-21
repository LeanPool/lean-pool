/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPairs
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordMax

/-! # Coord Uniform -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
theorem coord_forces_right (G : V → V → Prop) (A B : Finset V) (n : ℤ)
    (ha : n < (A.card : ℤ)) (hp : 0 < score G A B n) :
    n < (B.card : ℤ) := by
  have ht := (err_nonneg _ _ _).trans_lt (sub_pos.mp hp)
  by_contra! h
  exact (not_le_of_gt ht) (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le) (sub_nonpos.mpr h))

open scoped Classical in
theorem coord_forces_left (G : V → V → Prop) (A B : Finset V) (n : ℤ)
    (hb : n < (B.card : ℤ)) (hp : 0 < score G A B n) :
    n < (A.card : ℤ) := by
  apply coord_forces_right G B A n hb
  rwa [score_swap G B A]

open scoped Classical in
theorem coord_flat_value {G : V → V → Prop} (ho : oriented G)
    (A B U : Finset V) (n : ℤ) (v : V)
    (hflat : ∀ x ∈ U, ∀ y : V, adj G x y ↔ adj G v y)
    (h0 : Disjoint A U) (h1 : Disjoint B U) (X Y : Finset V) (hx : X ⊆ U) (hy : Y ⊆ U) :
    score G (A ∪ X) (B ∪ Y) n = score G A B n +
      (X.card : ℤ) * (deg (adj G) B v - deg (adj G) A v - n) +
      (Y.card : ℤ) * (deg (adj G) A v - deg (adj G) B v - n) := by
  have hlink (I J : Finset V) (hi : I ⊆ U) :
      links G I J = (I.card : ℤ) * deg (adj G) J v := by
    calc
      _ = ∑ _x ∈ I, deg (adj G) J v := by
        exact sum_congr rfl fun x hx' =>
          sum_congr rfl fun y _ => by rw [hflat x (hi hx') y]
      _ = _ := by simp
  have hzero (I : Finset V) (hi : I ⊆ U) : deg (adj G) I v = 0 := by
    apply sum_eq_zero
    intro y h
    have hny : ¬adj G v y := fun h' =>
      (adj_symm0 ho).1 y ((hflat y (hi h) y).mpr h')
    simp [bit, hny]
  have harc (I : Finset V) (hi : I ⊆ U) : arcs G I = 0 := by
    have h := links_diag ho I
    rw [hlink I I hi, hzero I hi, mul_zero] at h
    omega
  rw [score_add ho A B X Y n (h0.mono_right hx) (h1.mono_right hy),
    hlink X A hx, hlink X B hx, hlink Y B hy, hlink Y A hy,
    harc X hx, harc Y hy, hlink X Y hx, hzero Y hy]
  ring

open scoped Classical in
theorem coord_flat_round {G : V → V → Prop} (ho : oriented G)
    (A B U : Finset V) (n : ℤ) (v : V)
    (hflat : ∀ x ∈ U, ∀ y : V, adj G x y ↔ adj G v y)
    (hd : Disjoint A B) (ha : n < (A.card : ℤ)) (hb : n < (B.card : ℤ))
    (hp : 0 < score G A B n) :
    ∃ A' B' : Finset V,
      (A' = A \ U ∨ A' = (A \ U) ∪ U) ∧
      (B' = B \ U ∨ B' = (B \ U) ∪ U) ∧
      Disjoint A' B' ∧ n < (A'.card : ℤ) ∧ n < (B'.card : ℤ) ∧ 0 < score G A' B' n := by
  let A₀ := A \ U
  let B₀ := B \ U
  let X := A ∩ U
  let Y := B ∩ U
  have h0 : Disjoint A₀ U := sdiff_disjoint
  have h1 : Disjoint B₀ U := sdiff_disjoint
  have h01 : Disjoint A₀ B₀ := (hd.mono_left sdiff_subset).mono_right sdiff_subset
  have hx : X ⊆ U := inter_subset_right
  have hy : Y ⊆ U := inter_subset_right
  have hxy : Disjoint X Y := (hd.mono_left inter_subset_left).mono_right inter_subset_left
  have expand := coord_flat_value ho A₀ B₀ U n v hflat h0 h1
  have ha0 : A₀ ∪ X = A := sdiff_union_inter _ _
  have hb0 : B₀ ∪ Y = B := sdiff_union_inter _ _
  let s := deg (adj G) B₀ v - deg (adj G) A₀ v - n
  let t := deg (adj G) A₀ v - deg (adj G) B₀ v - n
  have he : score G A B n = score G A₀ B₀ n + (X.card : ℤ) * s + (Y.card : ℤ) * t := by
    have h := expand X Y hx hy
    rwa [ha0, hb0] at h
  have hsum : (X.card : ℤ) + Y.card ≤ (U.card : ℤ) := by
    have h := card_le_card (union_subset hx hy)
    rw [card_union_of_disjoint hxy] at h
    omega
  have hA : A ⊆ A₀ ∪ U := by
    exact ha0 ▸ union_subset_union (Subset.refl _) hx
  have hB : B ⊆ B₀ ∪ U := by
    exact hb0 ▸ union_subset_union (Subset.refl _) hy
  have hxa : ∀ I : Finset V, I ⊆ U →
      score G (A₀ ∪ I) B₀ n = score G A₀ B₀ n + (I.card : ℤ) * s := by
    intro I hi
    simpa [s] using expand I ∅ hi (empty_subset _)
  have hyb : ∀ I : Finset V, I ⊆ U →
      score G A₀ (B₀ ∪ I) n = score G A₀ B₀ n + (I.card : ℤ) * t := by
    intro I hi
    simpa [t] using expand ∅ I (empty_subset _) hi
  by_cases hmax : 0 ≤ s ∧ t ≤ s
  · have hle := mul_le_mul_of_nonneg_right hsum hmax.1
    have hle' := mul_le_mul_of_nonneg_left hmax.2 (show (0 : ℤ) ≤ Y.card by omega)
    have hp' : 0 < score G (A₀ ∪ U) B₀ n := by
      rw [hxa _ Subset.rfl]
      linarith only [hp, he, hle, hle']
    have ha' : n < ((A₀ ∪ U).card: ℤ) := by have h := card_le_card hA; omega
    exact ⟨_, _, Or.inr rfl, Or.inl rfl, disjoint_union_left.mpr ⟨h01, h1.symm⟩,
      ha', coord_forces_right _ _ _ _ ha' hp', hp'⟩
  by_cases hmax' : 0 ≤ t ∧ s ≤ t
  · have hle := mul_le_mul_of_nonneg_right hsum hmax'.1
    have hle' := mul_le_mul_of_nonneg_left hmax'.2 (show (0 : ℤ) ≤ X.card by omega)
    have hp' : 0 < score G A₀ (B₀ ∪ U) n := by
      rw [hyb _ Subset.rfl]
      linarith only [hp, he, hle, hle']
    have hb' : n < ((B₀ ∪ U).card: ℤ) := by have h := card_le_card hB; omega
    exact ⟨_, _, Or.inl rfl, Or.inr rfl, disjoint_union_right.mpr ⟨h01, h0⟩,
      coord_forces_left _ _ _ _ hb' hp', hb', hp'⟩
  have hxs : (X.card : ℤ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have hyt : (Y.card : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have hp' : 0 < score G A₀ B₀ n := by omega
  have hh := hyb Y hy
  rw [hb0] at hh
  have ha' := coord_forces_left G A₀ B n hb (by omega)
  exact ⟨_, _, Or.inl rfl, Or.inl rfl, h01, ha', coord_forces_right _ _ _ _ ha' hp', hp'⟩

end Fdf
