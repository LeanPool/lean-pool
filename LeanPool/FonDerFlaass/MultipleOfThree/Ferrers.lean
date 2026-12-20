/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersAssemble
public import LeanPool.FonDerFlaass.MultipleOfThree.GlobalTransport
public import LeanPool.FonDerFlaass.MultipleOfThree.GlobalSort

/-! # Ferrers -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
theorem ferrers_sorted_prefix_card (A : Finset V) (e : Fin A.card ≃ ↥A)
    (j : ℕ) (hj : j ≤ A.card) :
    (fPrefix A (globalIdx A e) j).card = j := by
  let F : Fin j ↪ V :=
    ⟨fun i => (e ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩).val, fun i k eq => by
      apply Fin.ext
      have hh := e.injective (Subtype.ext eq)
      exact congrArg (fun x : Fin A.card => x.val) hh⟩
  have hF : (Finset.univ : Finset (Fin j)).map F = fPrefix A (globalIdx A e) j := by
    ext a
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := mem_map.mp h
      subst a
      refine mem_filter.mpr ⟨(e ⟨i.val, _⟩).prop, ?_⟩
      rw [show F i = (e ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩).val from rfl,
        globalIdx_get]
      exact i.isLt
    · intro h
      obtain ⟨ha, hidx⟩ := mem_filter.mp h
      have he : (e.symm ⟨a, ha⟩).val < j := by simpa [globalIdx, ha] using hidx
      refine mem_map.mpr ⟨⟨(e.symm ⟨a, ha⟩).val, he⟩, mem_univ _, ?_⟩
      change (e ⟨(e.symm ⟨a, ha⟩).val, _⟩).val = a
      simp
  rw [←hF, card_map, card_univ, Fintype.card_fin]

open scoped Classical in
theorem qsum_ferrers (G : V → V → Prop) (A B : Finset V) (r : ℤ)
    (ho : oriented G) (hc : clean G) (hd : Disjoint A B)
    (hr : 2 ≤ r) (ha : r ≤ (A.card : ℤ)) (_hb : r ≤ (B.card : ℤ)) (h0 : arcs G B = 0) :
    3 * qsum G (A ∪ B) r ≥ r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G A B := by
  obtain ⟨e, he⟩ := globalSortedEnum A (fun a => deg G B a + fMiss G B a)
  let idx := globalIdx A e
  have hnon : 0 ≤ r := by omega
  have hR : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hnon
  have hrN : 1 ≤ r.toNat := by omega
  have haN : r.toNat ≤ A.card := by omega
  have hget (a : V) (ha : a ∈ A) : idx a = (e.symm ⟨a, ha⟩).val := by
    simp [idx, globalIdx, ha]
  have hinj : Set.InjOn idx (A : Set V) := by
    intro a aA b bA hab
    rw [hget a aA, hget b bA] at hab
    have hh := e.symm.injective (Fin.ext hab)
    exact congrArg Subtype.val hh
  have hidx (a : V) (aA : a ∈ A) : idx a < A.card := by
    rw [hget a aA]
    exact (e.symm ⟨a, aA⟩).isLt
  have hmono (a : V) (aA : a ∈ A) (b : V) (bA : b ∈ A) (h : idx a < idx b) :
      deg G B a + fMiss G B a ≤ deg G B b + fMiss G B b := by
    rw [hget a aA, hget b bA] at h
    have hh := he (show e.symm ⟨a, aA⟩ ≤ e.symm ⟨b, bA⟩ from Nat.le_of_lt h)
    simpa only [Equiv.apply_symm_apply] using hh
  have hass := ferrers_assemble G A B idx r.toNat ho hc hd h0 hrN haN hinj hidx
    (ferrers_sorted_prefix_card A e) hmono (ferrers_cut_sum_eq G A B e r.toNat haN ho)
  rwa [hR] at hass

end Fdf
