/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersBudget
public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersFinish

/-! # Ferrers Missing -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
/-- The earlier non-neighbours of `v` before the additional cutoff `c`. -/
def fPrior (G : V → V → Prop) (A : Finset V) (idx : V → ℕ) (c : ℕ) (v : V) :
    Finset V := (fPrefix A idx (min c (idx v))).filter fun u => ¬adj G u v

open scoped Classical in
theorem ferrers_missing_swap (G : V → V → Prop) (A B : Finset V)
    (idx : V → ℕ) (c : ℕ) :
    (∑ u ∈ fPrefix A idx c, ∑ v ∈ fNonAdj G (fAhead A idx u) u, fMiss G B v) =
      ∑ v ∈ A, ((fPrior G A idx c v).card: ℤ) * fMiss G B v := by
  simp only [fPrefix, fNonAdj, fAhead, sum_filter]
  have hh (u v : V) : (if idx u < c then (if idx u < idx v then
      (if ¬adj G u v then fMiss G B v else 0) else 0) else 0) =
      (if idx u < min c (idx v) then (if ¬adj G u v then fMiss G B v else 0) else 0) := by
    simp only [lt_min_iff]
    by_cases h1 : idx u < c <;> by_cases h2 : idx u < idx v <;> simp [h1, h2]
  rw [show (∑ u ∈ A, (if idx u < c then
      (∑ v ∈ A, if idx u < idx v then (if ¬adj G u v then fMiss G B v else 0) else 0)
      else 0)) =
      ∑ u ∈ A, ∑ v ∈ A, if idx u < c then (if idx u < idx v then
      (if ¬adj G u v then fMiss G B v else 0) else 0) else 0 by
    apply sum_congr rfl
    intro u _
    split <;> simp [*]]
  simp_rw [hh]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  unfold fPrior fPrefix
  rw [←sum_filter, ←sum_filter, sum_const, nsmul_eq_mul]

open scoped Classical in
theorem ferrers_missing_pay (G : V → V → Prop) (A B : Finset V) (idx : V → ℕ)
    (c : ℕ) (hA : ∀ a ∈ A, idx a < A.card)
    (hcard : ∀ j ≤ A.card, (fPrefix A idx j).card = j) (hca : c ≤ A.card) :
    (∑ u ∈ fPrefix A idx c, ∑ v ∈ fNonAdj G (fAhead A idx u) u, fMiss G B v) +
      (∑ v ∈ A, fMiss G B v * min (fEarlyOut G A idx v) (max 0 ((c : ℤ) - idx v))) ≤
        (c : ℤ) * miss G A B := by
  rw [ferrers_missing_swap, ←sum_add_distrib]
  unfold miss
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  have h1 := card_le_card (filter_subset (fun u => ¬adj G u v) (fPrefix A idx (min c (idx v))))
  have h2 : (fPrior G A idx c v).card ≤ c := by
    change ((fPrefix A idx (min c (idx v))).filter (fun u => ¬adj G u v)).card ≤ c
    rw [hcard _ (le_trans (min_le_left _ _) hca)] at h1
    exact le_trans h1 (min_le_left _ _)
  let E := (fBehind A idx v).filter (G v)
  have hE : (E.card : ℤ) = fEarlyOut G A idx v :=
    ferrers_card_filter (p := G v) _
  have hD : Disjoint (fPrior G A idx c v) E := by
    refine disjoint_left.mpr ?_
    intro u hu hE
    exact (mem_filter.mp hu).2 (Or.inr (mem_filter.mp hE).2)
  have hsub : fPrior G A idx c v ∪ E ⊆ fPrefix A idx (idx v) := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · have hh := mem_filter.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_right _ _)⟩
    · exact (mem_filter.mp h).1
  have h3 := card_le_card hsub
  rw [card_union_of_disjoint hD, hcard _ (Nat.le_of_lt (hA v hv))] at h3
  have hp := ferrers_early_budget (idx v) c _ _ h3 h2
  rw [hE] at hp
  have hm : 0 ≤ fMiss G B v := sum_nonneg fun _ _ => bit_nonneg _
  have hh := mul_le_mul_of_nonneg_right hp hm
  convert hh using 1 <;> unfold fMiss <;> ring

end Fdf
