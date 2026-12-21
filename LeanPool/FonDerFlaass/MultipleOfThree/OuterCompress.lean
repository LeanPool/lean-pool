/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.OuterExpand

/-! # Outer Compress -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section
namespace Fdf

variable {V : Type}

open scoped Classical in
/-- The vertices of the core part `A` missing an edge from the exterior vertex `z`. -/
def outerMissingSet (R : V → V → Prop) (A : Finset V) (z : V) : Finset V :=
  A.filter fun u => ¬ R z u

open scoped Classical in
theorem outerMissingSet_sub (R : V → V → Prop) (A : Finset V) (z : V) :
    outerMissingSet R A z ⊆ A := Finset.filter_subset _ _

open scoped Classical in
theorem outerMissingSet_card (R : V → V → Prop) (A : Finset V) (z : V) :
    ((outerMissingSet R A z).card : ℤ) = outerMiss R A z := by
  have hbit (u : V) : bit (¬ R z u) = 1 - bit (R z u) := by
    by_cases h : R z u <;> simp [bit, h]
  have hc : ((outerMissingSet R A z).card : ℤ) = ∑ u ∈ A, bit (¬ R z u) := by
    calc
      _ = ∑ _u ∈ A.filter (fun u => ¬ R z u), (1 : ℤ) := by simp [outerMissingSet]
      _ = _ := by
        rw [Finset.sum_filter]
        exact sum_congr rfl fun x _ => by by_cases h : R z x <;> simp [bit, h]
  rw [hc]
  simp [hbit, outerMiss, deg, Finset.sum_sub_distrib]

open scoped Classical in
theorem outerMiss_nonneg (R : V → V → Prop) (A : Finset V) (z : V) :
    0 ≤ outerMiss R A z := by rw [← outerMissingSet_card]; exact Int.natCast_nonneg _

open scoped Classical in
theorem outerMiss_le (R : V → V → Prop) (A : Finset V) (z : V) :
    outerMiss R A z ≤ A.card := by
  rw [← outerMissingSet_card]
  exact_mod_cast Finset.card_le_card (outerMissingSet_sub R A z)

open scoped Classical in
/-- Classify an exterior vertex by whether it has at most as many missing edges into `B` as into
`A`. -/
def outerType (R : V → V → Prop) (A B : Finset V) (z : V) : Prop :=
  outerMiss R B z ≤ outerMiss R A z

open scoped Classical in
/-- The absolute difference of the two missing degrees of an exterior vertex. -/
def outerSize (R : V → V → Prop) (A B : Finset V) (z : V) : ℤ :=
  |outerMiss R A z - outerMiss R B z|

open scoped Classical in
/-- The smaller of the missing degrees into the two core parts. -/
def outerSmall (R : V → V → Prop) (A B : Finset V) (z : V) : ℤ :=
  min (outerMiss R A z) (outerMiss R B z)

open scoped Classical in
/-- The size of the symmetric difference of two vertex sets. -/
def outerDist (A B : Finset V) : ℤ :=
  ((A\B).card : ℤ) + ((B\A).card : ℤ)

open scoped Classical in
theorem outerDist_eq (A B : Finset V) :
    outerDist A B = (A.card : ℤ) + (B.card : ℤ) - 2 * ((A ∩ B).card : ℤ) := by
  have ha : (A\B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter _ _
  have hb : (B\A).card + (A ∩ B).card = B.card := by
    simpa [Finset.inter_comm] using Finset.card_sdiff_add_card_inter B A
  unfold outerDist
  omega

open scoped Classical in
theorem outerDist_comp (X Y K L : Finset V) (hK : K ⊆ X) (hL : L ⊆ Y) :
    |outerDist X Y - outerDist K L| ≤
      (X.card : ℤ) - (K.card : ℤ) + ((Y.card : ℤ) - (L.card : ℤ)) := by
  have hi : K ∩ L ⊆ X ∩ Y :=
    fun u hu => Finset.mem_inter.mpr
      ⟨hK (Finset.mem_inter.mp hu).1, hL (Finset.mem_inter.mp hu).2⟩
  have hd : (X ∩ Y)\(K ∩ L) ⊆ (X\K) ∪ (Y\L) := by
    intro u hu
    have hxy := Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1
    have hn := (Finset.mem_sdiff.mp hu).2
    apply Finset.mem_union.mpr
    by_cases hk : u ∈ K
    · right
      exact Finset.mem_sdiff.mpr ⟨hxy.2, fun hl => hn (Finset.mem_inter.mpr ⟨hk, hl⟩)⟩
    · left
      exact Finset.mem_sdiff.mpr ⟨hxy.1, hk⟩
  have hdc := (Finset.card_le_card hd).trans (Finset.card_union_le _ _)
  have h1 := Finset.card_sdiff_add_card_inter (X ∩ Y) (K ∩ L)
  have h2 := Finset.card_sdiff_add_card_inter X K
  have h3 := Finset.card_sdiff_add_card_inter Y L
  have h4 := Finset.card_le_card hi
  rw [Finset.inter_eq_right.mpr hi] at h1
  rw [Finset.inter_eq_right.mpr hK] at h2
  rw [Finset.inter_eq_right.mpr hL] at h3
  rw [outerDist_eq, outerDist_eq, abs_le]
  omega

open scoped Classical in
theorem outerDiff_eq (R : V → V → Prop) (U : Finset V) (z w : V) :
    outerDiff R U z w = outerDist (outerMissingSet R U z) (outerMissingSet R U w) := by
  classical
  let X := outerMissingSet R U z
  let Y := outerMissingSet R U w
  have hset : U.filter (fun v => ¬(R z v ↔ R w v)) = (X\Y) ∪ (Y\X) := by
    ext v
    by_cases hz : R z v <;> by_cases hw : R w v <;>
      simp [X, Y, outerMissingSet, hz, hw]
  have hd : Disjoint (X\Y) (Y\X) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hv').1
  change outerDiff R U z w = outerDist X Y
  calc
    _ = ((U.filter (fun v => ¬(R z v ↔ R w v))).card : ℤ) := by
      calc
        _ = ∑ _v ∈ U.filter (fun v => ¬(R z v ↔ R w v)), (1 : ℤ) := by
          rw [Finset.sum_filter]
          unfold outerDiff
          exact sum_congr rfl fun x _ => by by_cases h : R z x ↔ R w x <;> simp [bit, h]
        _ = _ := by simp
    _ = _ := by rw [hset, Finset.card_union_of_disjoint hd, Nat.cast_add]; rfl

open scoped Classical in
theorem outer_choose_missing (R : V → V → Prop) (A B : Finset V) :
    ∃ K : V → Finset V, ∀ z,
      K z ⊆ outerMissingSet R (A ∪ B) z ∧
      (if outerType R A B z then K z ⊆ A else K z ⊆ B) ∧
      ((K z).card : ℤ) = outerSize R A B z := by
  classical
  have h (z : V) : ∃ K : Finset V,
      K ⊆ outerMissingSet R (A ∪ B) z ∧
      (if outerType R A B z then K ⊆ A else K ⊆ B) ∧
      (K.card : ℤ) = outerSize R A B z := by
    let a := outerMissingSet R A z
    let b := outerMissingSet R B z
    have ha : (a.card : ℤ) = outerMiss R A z := outerMissingSet_card _ _ _
    have hb : (b.card : ℤ) = outerMiss R B z := outerMissingSet_card _ _ _
    by_cases hp : outerType R A B z
    · have hl : b.card ≤ a.card := by
        unfold outerType at hp
        omega
      obtain ⟨K, hKa, hcard⟩ := Finset.exists_subset_card_eq
        (show a.card - b.card ≤ a.card by omega)
      refine ⟨K, ?_, ?_, ?_⟩
      · intro u hu
        have hh := Finset.mem_filter.mp (hKa hu)
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hh.1, hh.2⟩
      · rw [ite_eq_left hp]
        exact hKa.trans (outerMissingSet_sub R A z)
      · unfold outerSize
        rw [← ha, ← hb, abs_of_nonneg (by omega), hcard]
        omega
    · have hl : a.card ≤ b.card := by
        unfold outerType at hp
        omega
      obtain ⟨K, hKb, hcard⟩ := Finset.exists_subset_card_eq
        (show b.card - a.card ≤ b.card by omega)
      refine ⟨K, ?_, ?_, ?_⟩
      · intro u hu
        have hh := Finset.mem_filter.mp (hKb hu)
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hh.1, hh.2⟩
      · rw [ite_eq_right hp]
        exact hKb.trans (outerMissingSet_sub R B z)
      · unfold outerSize
        rw [← ha, ← hb, abs_of_nonpos (by omega), hcard]
        omega
  exact ⟨fun z => Classical.choose (h z), fun z => Classical.choose_spec (h z)⟩

open scoped Classical in
theorem outerMissingSet_union_card (R : V → V → Prop) (A B : Finset V)
    (hAB : Disjoint A B) (z : V) :
    ((outerMissingSet R (A ∪ B) z).card : ℤ) =
      outerMiss R A z + outerMiss R B z := by
  rw [outerMissingSet_card]
  unfold outerMiss deg
  rw [Finset.card_union_of_disjoint hAB, Nat.cast_add, Finset.sum_union hAB]
  ring

open scoped Classical in
theorem outerDist_limited (A K L : Finset V) (hK : K ⊆ A) (hL : L ⊆ A) :
    outerDist K L ≤ (K.card : ℤ) + (L.card : ℤ) ∧
      outerDist K L ≤ 2 * (A.card : ℤ) - (K.card : ℤ) - (L.card : ℤ) := by
  have h := Finset.card_union_add_card_inter K L
  have hsub : K ∪ L ⊆ A := Finset.union_subset hK hL
  have hb := Finset.card_le_card hsub
  rw [outerDist_eq]
  omega

end Fdf
