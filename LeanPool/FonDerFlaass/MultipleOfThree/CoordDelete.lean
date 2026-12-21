/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPairs
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordMax
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreSplit

/-! # Coord Delete -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
theorem coord_deg_compl (R : V → V → Prop) (A : Finset V) (v : V) :
    deg R A v + deg (fun a b => ¬R a b) A v = A.card := by
  unfold deg
  rw [← sum_add_distrib]
  calc
    _ = ∑ _u ∈ A, (1 : ℤ) := by
      exact sum_congr rfl fun u _ => by by_cases h : R v u <;> simp [bit, h]
    _ = _ := by simp

open scoped Classical in
theorem score_erase_left {G : V → V → Prop} (ho : oriented G)
    (A B : Finset V) (n : ℤ) (v : V) (hv : v ∈ A) :
    score G (A.erase v) B n =
    score G A B n - ((B.card : ℤ) - n) + deg (adj G) A v + deg (fun a b => ¬ adj G a b) B v := by
  have hda : Disjoint {v} (A.erase v) := disjoint_singleton_left.mpr (notMem_erase _ _)
  have hu : {v} ∪ A.erase v = A := by rw [singleton_union, insert_erase hv]
  have hs := arcs_union ho _ _ hda
  have ht := links_union_left G _ _ B hda
  have hd : deg (adj G) (A.erase v) v = deg (adj G) A v := by
    unfold deg
    rw [← add_sum_erase A _ hv]
    simp [bit, (adj_symm0 ho).1 v]
  rw [hu, arcs_one ho, links_one, hd] at hs
  rw [hu, links_one] at ht
  have hc : ((A.erase v).card: ℤ) = (A.card : ℤ) - 1 := by
    have hh := card_erase_add_one hv
    omega
  rw [score_linear, score_linear, hc]
  linarith only [ht, hs, coord_deg_compl (adj G) B v]

open scoped Classical in
theorem coord_delta_aux {G : V → V → Prop} (ho : oriented G) (S A B : Finset V)
    (n : ℤ) (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (hna : n < (A.card : ℤ)) (hnb : n < (B.card : ℤ)) (hbest : bestCore G S A B n)
    (v : V) (hv : v ∈ A) :
    deg (adj G) A v + deg (fun a b => ¬adj G a b) B v ≤
    (B.card : ℤ) - n + score G A B n / ((A.card : ℤ) + B.card - 2 * n - 1) := by
  have hc : ((A.erase v).card: ℤ) = (A.card : ℤ) - 1 := by
    have hh := card_erase_add_one hv
    omega
  have h := hbest (A.erase v) B ((erase_subset _ _).trans ha) hb
    (hd.mono_left (erase_subset _ _)) (by omega) hnb.le
  unfold pot at h
  rw [score_erase_left ho A B n v hv, hc] at h
  rw [← sub_le_iff_le_add', Int.le_ediv_iff_mul_le (by omega)]
  linarith only [h]

open scoped Classical in
theorem coord_delta {G : V → V → Prop} (ho : oriented G) (S A B : Finset V)
    (n α β r : ℤ) (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (hα : 0 < α) (hβ : 0 < β) (hr : α + β = r)
    (hA : (A.card : ℤ) = n + α) (hB : (B.card : ℤ) = n + β)
    (hbest : bestCore G S A B n) :
    (∀ v ∈ A, deg (jj G A B) (A ∪ B) v ≤ β + (α * β - err G A B) / (r - 1)) ∧
    (∀ v ∈ B, deg (jj G A B) (A ∪ B) v ≤ α + (α * β - err G A B) / (r - 1)) := by
  have hs : score G A B n = α * β - err G A B := by
    unfold score
    rw [hA, hB]
    ring
  constructor
  · intro v hv
    rw [← coreJ_adj, coreJ_deg_left (adj G) hd hv]
    have h := coord_delta_aux ho S A B n ha hb hd (by omega) (by omega) hbest v hv
    rw [hs, show (B.card : ℤ) - n = β by omega,
      show (A.card : ℤ) + B.card - 2 * n - 1 = r - 1 by omega] at h
    exact h
  · intro v hv
    rw [← coreJ_adj, coreJ_deg_right (adj G) hd hv]
    have hbest' : bestCore G S B A n := by
      intro X Y hx hy hxy hnx hny
      rw [pot_swap G B A]
      exact hbest X Y hx hy hxy hnx hny
    have h := coord_delta_aux ho S B A n hb ha hd.symm (by omega) (by omega) hbest' v hv
    rw [score_swap G B A, hs, show (A.card : ℤ) - n = α by omega,
      show (B.card : ℤ) + A.card - 2 * n - 1 = r - 1 by omega] at h
    exact h
end Fdf
