/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianLayerCake
import Mathlib.Data.Finset.SDiff

/-! # Eq15 Finite Native Quota Layer Cake -/

public section
noncomputable section
open Set Filter MeasureTheory

namespace C181Broader

/-- There is an exact top-k success set in the actual finite barrier
family, with all ties kept as distinct indexed modes. -/
theorem eq15_finite_native_top_quota {I : Type*} [DecidableEq I] (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (H : Finset I) (k : ℕ) (hk : k ≤ H.card) :
    ∃ (J : Finset I) (z : ℝ), J ⊆ H ∧ J.card = k ∧ 0 ≤ z ∧
      (∀ i ∈ J, z ≤ a i) ∧ (∀ i ∈ H \ J, a i ≤ z) := by
  induction k generalizing H with
  | zero =>
    by_cases hH : H.Nonempty
    · obtain ⟨i, _, hmax⟩ := H.exists_max_image a hH
      refine ⟨∅, a i, Finset.empty_subset _, Finset.card_empty, ha i, by simp, ?_⟩
      intro j hj
      exact hmax j (Finset.mem_sdiff.mp hj).1
    · have hE : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
      subst H
      exact ⟨∅, 0, Finset.empty_subset _, Finset.card_empty, le_rfl, by simp, by simp⟩
  | succ k ih =>
    have hH : H.Nonempty := Finset.card_pos.mp ((Nat.zero_lt_succ k).trans_le hk)
    obtain ⟨i, hi, hmax⟩ := H.exists_max_image a hH
    have hcard := Finset.card_erase_add_one hi
    have hk' : k ≤ (H.erase i).card := by omega
    obtain ⟨J, z, hJ, hJcard, hz, hin, hout⟩ := ih (H.erase i) hk'
    have hiJ : i ∉ J := fun h => (Finset.mem_erase.mp (hJ h)).1 rfl
    refine ⟨insert i J, min z (a i), ?_, ?_, le_min hz (ha i), ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact (Finset.mem_erase.mp (hJ hj)).2
    · rw [Finset.card_insert_of_notMem hiJ, hJcard]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hin j hj)
    · intro j hj
      obtain ⟨hjH, hjN⟩ := Finset.mem_sdiff.mp hj
      have hji : j ≠ i := fun h => hjN (Finset.mem_insert.mpr (Or.inl h))
      have hjJ : j ∉ J := fun h => hjN (Finset.mem_insert.mpr (Or.inr h))
      have hjD : j ∈ H.erase i \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hji, hjH⟩, hjJ⟩
      exact le_min (hout j hjD) (hmax j hjH)

/-- Exact clipped layer cake after choosing the largest k barriers.
The equality includes ties at the quota and uses the strict survival
count in Eq. (13) on the very same original finite mode family. -/
theorem eq15_finite_native_quota_layer_cake {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (C : ℝ) (ha0 : ∀ i, 0 ≤ a i) (haC : ∀ i, a i ≤ C)
    (J : Finset I) {z : ℝ} (hz₀ : 0 ≤ z) (hzC : z ≤ C)
    (hin : ∀ i ∈ J, z ≤ a i) (hout : ∀ i ∉ J, a i ≤ z) :
    (∑ i ∈ Finset.univ \ J, a i) =
      ∫ t in Ioc (0 : ℝ) C, max ((eq14NativeStrictLevelCount a t : ℝ)-(J.card : ℝ)) 0 := by
  let a' (i : I) := if i ∈ J then 0 else a i
  have hC : 0 ≤ C := hz₀.trans hzC
  have hai (i : I) : 0 ≤ a' i ∧ a' i ≤ C := by
    by_cases h : i ∈ J
    · simp only [a', ite_eq_left h, le_refl, true_and]; exact hC
    · simpa only [a', ite_eq_right h] using And.intro (ha0 i) (haC i)
  have hSum : (∑ i : I, a' i) = ∑ i ∈ Finset.univ \ J, a i := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by by_cases h : i ∈ J <;> simp [a', h])
  rw [← hSum, eq14_native_finite_layer_cake a' C (fun i => (hai i).1) (fun i => (hai i).2)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  let H := Finset.univ.filter (fun i => t < a i)
  have hCount : eq14NativeStrictLevelCount a' t = (H \ J).card := by
    unfold eq14NativeStrictLevelCount
    congr 1
    ext i
    by_cases h : i ∈ J <;> simp [a', H, h, not_lt.mpr ht.1.le]
  change (eq14NativeStrictLevelCount a' t : ℝ) = max ((H.card : ℝ)-(J.card : ℝ)) 0
  rw [hCount]
  by_cases htz : t < z
  · have hJ : J ⊆ H := fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, htz.trans_le (hin i hi)⟩
    have hh := Finset.card_le_card hJ
    rw [Finset.card_sdiff_of_subset hJ, Nat.cast_sub hh]
    exact (max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hh))).symm
  · have hHJ : H ⊆ J := by
      intro i hi
      by_contra hn
      exact htz ((Finset.mem_filter.1 hi).2.trans_le (hout i hn))
    rw [Finset.sdiff_eq_empty_iff_subset.2 hHJ, Finset.card_empty, Nat.cast_zero]
    exact (max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (Finset.card_le_card hHJ)))).symm

end C181Broader
