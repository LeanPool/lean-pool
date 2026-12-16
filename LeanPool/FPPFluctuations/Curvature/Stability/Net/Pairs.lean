/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Counting by products of fractional covers, and converting separated heights to intervals. -/

public section

open scoped BigOperators

namespace FPPCurvature

/-- If each representative charges mass at least one, and any pair it shares with another
representative is exceptional, the number of representatives is at most twice the total mass. -/
theorem visitNet_card_le_of_charged_pairs {ι α : Type*} (S : Finset ι) (V bad : Finset α)
    (pairs : ι → Finset α) (weight : α → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (hsub : ∀ i ∈ S, pairs i ⊆ V) (hcharge : ∀ i ∈ S, 1 ≤ ∑ x ∈ pairs i, weight x)
    (hbad : ∑ x ∈ bad, weight x ≤ 1 / 2)
    (hshared : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ pairs i, x ∈ pairs j → x ∈ bad) :
    (S.card : ℝ) ≤ 2 * ∑ x ∈ V, weight x := by
  classical
  let good (i : ι) := pairs i \ bad
  have hgood (i : ι) (hi : i ∈ S) : ∀ x ∈ good i, x ∈ V :=
    fun _ hx => hsub i hi (Finset.mem_sdiff.mp hx).1
  have hmass (i : ι) (hi : i ∈ S) : 1 / 2 ≤ ∑ x ∈ good i, weight x := by
    have hsplit := Finset.sum_sdiff (s₁ := pairs i ∩ bad) (s₂ := pairs i)
      (f := weight) Finset.inter_subset_left
    rw [show pairs i \ (pairs i ∩ bad) = good i by
      ext x
      simp only [good, Finset.mem_sdiff, Finset.mem_inter]
      tauto] at hsplit
    have hle : ∑ x ∈ pairs i ∩ bad, weight x ≤ ∑ x ∈ bad, weight x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun x _ _ => hw x)
    linarith only [hsplit, hle, hbad, hcharge i hi]
  have hdis : (↑S : Set ι).PairwiseDisjoint good := by
    intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun {_} hx hy => (Finset.mem_sdiff.mp hx).2
      (hshared i hi j hj hij _ (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1)
  have htotal : ∑ x ∈ S.biUnion good, weight x ≤ ∑ x ∈ V, weight x :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => let ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx; hgood i hi x hxi)
      (fun x _ _ => hw x)
  rw [Finset.sum_biUnion hdis] at htotal
  have hsum : ∑ _ ∈ S, (1 / 2 : ℝ) ≤ ∑ i ∈ S, ∑ x ∈ good i, weight x :=
    Finset.sum_le_sum hmass
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith only [htotal, hsum]

/-- A finite set whose separated subsets have at most `K` elements is covered by `K`
intervals of length `l` with integer left endpoints. -/
theorem visitNet_exists_intervals_of_card_le (Y : Finset ℤ) {l : ℝ} (hl : 0 ≤ l) (K : ℕ)
    (hcard : ∀ S : Finset ℤ, S ⊆ Y → (↑S : Set ℤ).Pairwise
      (fun x y => l < |((x - y : ℤ) : ℝ)|) → S.card ≤ K) :
    ∃ cs : Finset ℤ, cs.card ≤ K ∧ ∀ y ∈ Y, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ l := by
  classical
  induction K generalizing Y with
  | zero =>
    refine ⟨∅, rfl.le, fun y hy => ?_⟩
    have h := hcard {y} (Finset.singleton_subset_iff.mpr hy) (by simp)
    simp at h
  | succ K ih =>
    by_cases hY : Y.Nonempty
    · let c := Y.min' hY
      have hc : c ∈ Y := Y.min'_mem hY
      have hcy (y : ℤ) (hy : y ∈ Y) : c ≤ y := Y.min'_le y hy
      let Z := Y.filter fun y => l < ((y - c : ℤ) : ℝ)
      have hcZ : c ∉ Z := by simp [Z, not_lt.mpr hl]
      have hnew (S : Finset ℤ) (hS : S ⊆ Z) (hpair : (↑S : Set ℤ).Pairwise
          (fun x y => l < |((x - y : ℤ) : ℝ)|)) : S.card ≤ K := by
        have hsY : insert c S ⊆ Y := Finset.insert_subset hc (hS.trans (Finset.filter_subset _ _))
        have hdist (y : ℤ) (hy : y ∈ S) : l < |((y - c : ℤ) : ℝ)| :=
          ((Finset.mem_filter.mp (hS hy)).2).trans_le (le_abs_self _)
        have hsep : (↑(insert c S) : Set ℤ).Pairwise
            (fun x y => l < |((x - y : ℤ) : ℝ)|) := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (hxy rfl).elim
          · simpa only [Int.cast_sub, abs_sub_comm (c : ℝ) (y : ℝ)] using hdist y hy
          · exact hdist x hx
          · exact hpair hx hy hxy
        have h := hcard (insert c S) hsY hsep
        rw [Finset.card_insert_of_notMem (fun hs => hcZ (hS hs))] at h
        omega
      obtain ⟨cs, hcs, hi⟩ := ih Z hnew
      refine ⟨insert c cs, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcs), fun y hy => ?_⟩
      by_cases hyl : ((y - c : ℤ) : ℝ) ≤ l
      · exact ⟨c, Finset.mem_insert_self _ _, hcy y hy, hyl⟩
      · obtain ⟨d, hd, hdy, hdl⟩ := hi y (Finset.mem_filter.mpr ⟨hy, lt_of_not_ge hyl⟩)
        exact ⟨d, Finset.mem_insert_of_mem hd, hdy, hdl⟩
    · exact ⟨∅, Nat.zero_le _, fun y hy => (hY ⟨y, hy⟩).elim⟩

end FPPCurvature
