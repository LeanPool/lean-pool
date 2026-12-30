/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Word.PositionedMass
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Split charges for sparse pairs of marked occurrences -/

@[expose] public section

namespace Burnside495

open Finset

theorem sparse_pair_charge {ι : Type*} (U V : Finset ι) (u v : ι → ℚ)
    (hU : U.card ≤ 2) (hV : V.card ≤ 2)
    (hu : ∀ i ∈ U, u i ≤ 15) (hv : ∀ i ∈ V, v i ≤ 15)
    (hcommon : U.card = 2 → V.card = 2 → ∃ k, k ∈ U ∧ k ∈ V)
    (hdouble : ∀ k i, k ∈ U → k ∈ V → i ∈ U → i ∈ V → k ≠ i →
      (u k + v k) + (u i + v i) ≤ 46)
    (htriple : ∀ i k j, i ∈ U → i ∉ V → k ∈ U → k ∈ V → j ∉ U → j ∈ V →
      u i + (u k + v k) + v j ≤ 46) :
    U.sum u + V.sum v ≤ 46 := by
  classical
  have bounded (S : Finset ι) (f : ι → ℚ) (hn : ℕ) (hs : S.card ≤ hn)
      (hf : ∀ i ∈ S, f i ≤ 15) : S.sum f ≤ (hn : ℚ) * 15 := calc
    _ ≤ ∑ _i ∈ S, (15 : ℚ) := sum_le_sum hf
    _ = (S.card : ℚ) * 15 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (Nat.cast_nonneg' 15)
  have one_two : (1 : ℚ) * 15 + 2 * 15 ≤ 46 :=
    by exact_mod_cast (show 1 * 15 + 2 * 15 ≤ 46 from Nat.le_succ 45)
  by_cases hs : U.card = 2
  · by_cases ht : V.card = 2
    · obtain ⟨k, hkU, hkV⟩ := hcommon hs ht
      have get (A : Finset ι) (hk : k ∈ A) (hc : A.card = 2) :
          ∃ a, a ≠ k ∧ A = {a,k} := by
        have he : (A.erase k).card = 1 := by rw [card_erase_of_mem hk, hc]
        obtain ⟨a, hea⟩ := card_eq_one.mp he
        have ha : a ∈ A.erase k := hea ▸ mem_singleton_self a
        exact ⟨a, (mem_erase.mp ha).1, by rw [← insert_erase hk, hea, pair_comm]⟩
      obtain ⟨i, hik, hUi⟩ := get U hkU hs
      obtain ⟨j, hjk, hVj⟩ := get V hkV ht
      have hiU : i ∈ U := hUi ▸ mem_insert_self _ _
      have hjV : j ∈ V := hVj ▸ mem_insert_self _ _
      rw [hUi, hVj, sum_pair hik, sum_pair hjk]
      by_cases hij : i = j
      · subst j
        calc
          _ = (u k + v k) + (u i + v i) := by ac_rfl
          _ ≤ _ := hdouble k i hkU hkV hiU hjV hik.symm
      · have hiV : i ∉ V := by simp only [hVj, mem_insert, mem_singleton, hij, hik, or_self,
          not_false_eq_true]
        have hjU : j ∉ U := by simp only [hUi, mem_insert, mem_singleton, Ne.symm hij, hjk,
            or_self, not_false_eq_true]
        calc
          _ = u i + (u k + v k) + v j := by ac_rfl
          _ ≤ _ := htriple i k j hiU hiV hkU hkV hjU hjV
    · have hz := add_le_add (bounded U u 2 hU hu) (bounded V v 1 (by omega) hv)
      simpa only [Nat.cast_ofNat, Nat.cast_one, add_comm (2 * (15 : ℚ))] using
        (hz.trans (by rw [add_comm]; exact one_two))
  · exact (add_le_add (bounded U u 1 (by omega) hu) (bounded V v 2 hV hv)).trans one_two

end Burnside495
