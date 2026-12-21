/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced
import LeanPool.KPZDirectedLandscape.TASEP.Minors.Complement2
import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced2

/-!
# Optional identity expansion

Specializing the diagonal weights to indicators retains precisely the terms
whose identity columns lie in the prescribed set.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem optional_compl_subset_iff {γ : Type*} [Fintype γ] [DecidableEq γ]
    (A S : Finset γ) :
    Finset.univ \ S ⊆ A ↔ Finset.univ \ A ⊆ S := by
  constructor <;> intro h a ha
  · by_contra hn
    exact (Finset.mem_sdiff.mp ha).2 (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩))
  · by_contra hn
    exact (Finset.mem_sdiff.mp ha).2 (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩))

open Classical in
private theorem optional_prod_indicator {γ : Type*} [DecidableEq γ] (A T : Finset γ) :
    (∏ a ∈ T, (if a ∈ A then 1 else 0 : ℝ)) = if T ⊆ A then 1 else 0 := by
  by_cases h : T ⊆ A
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun a ha => ite_eq_left (h ha)
  · rw [ite_eq_right h]
    have hn : ∃ a ∈ T, a ∉ A := Finset.not_subset.mp h
    obtain ⟨a, ha, hn⟩ := hn
    exact Finset.prod_eq_zero ha (ite_eq_right hn)

open Classical in
/-- The optional identity expansion sums the minors containing all forced sites
and every optional site outside `A`. -/
theorem det_add_optional_identity {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (L : Matrix (β ⊕ γ) (β ⊕ γ) ℝ) (A : Finset γ) :
    (Matrix.fromBlocks 0 0 0 (Matrix.diagonal (fun a : γ => if a ∈ A then 1 else 0)) + L).det =
      ∑ S ∈ Finset.univ.powerset with Finset.univ \ A ⊆ S, forcedMinor L S := by
  rw [det_add_optional_weights, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [optional_prod_indicator, det_optionalColumnMix_one,
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
  by_cases h : Finset.univ \ A ⊆ S
  · rw [ite_eq_left h, ite_eq_left ((optional_compl_subset_iff A S).mpr h), one_mul]
  · have hn := mt (optional_compl_subset_iff A S).mp h
    rw [ite_eq_right h, ite_eq_right hn, zero_mul]

end KPZDirectedLandscape.TASEP
