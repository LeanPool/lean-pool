/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceInteriorDistance

/-! # Triangle Linear Weight -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Valid open-triangle row index j has N+1−2j positions. -/
def rowWidth (N j : ℕ) : ℕ :=
  N + 1 - 2 * j

/-- The number of nonzero bits in a finite row. -/
def rowWeight (L : ℕ) (p : ℕ → ZMod 2) : ℕ :=
  ((range L).filter fun i => p i ≠ 0).card

/-- Total weight across all rows of the actual open triangle. -/
def triangleWeight (N : ℕ) (rows : ℕ → ℕ → ZMod 2) : ℕ :=
  ∑ j ∈ range (N / 2 + 1), rowWeight (rowWidth N j) (rows j)

theorem rowWeight_pos_iff (L : ℕ) (p : ℕ → ZMod 2) : 0 < rowWeight L p ↔ ∃ i < L, p i ≠ 0 :=
  by
  unfold rowWeight
  rw [card_pos]
  simp only [Finset.Nonempty, mem_filter, mem_range]

theorem row_eq_zero_of_weight_zero (L : ℕ) (p : ℕ → ZMod 2) (h : rowWeight L p = 0) (i : ℕ)
    (hi : i < L) : p i = 0 := by
  by_contra hp
  have hh := (rowWeight_pos_iff L p).2 ⟨i, hi, hp⟩
  omega

theorem period_three_of_zero_triples (p : ℕ → ZMod 2) (L : ℕ)
    (h : ∀ i, i + 2 < L → p i + p (i + 1) + p (i + 2) = 0) : ∀ i, i < L → p i = p (i % 3) :=
  by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hs : i < 3
    · rw [Nat.mod_eq_of_lt hs]
    · let j := i - 3
      have h₁ := h j (by unfold j; omega)
      have h₂ := h (j + 1) (by unfold j; omega)
      have e₁ : p j + (p (j + 1) + p (j + 2)) = 0 := by rw [← add_assoc, h₁]
      have e₂ : p i + (p (j + 1) + p (j + 2)) = 0 :=
        by
        have z : j + 1 + 2 = i := by unfold j; omega
        rw [z] at h₂
        simpa only [add_comm (p i), Nat.add_assoc] using h₂
      have he : p i = p j := add_right_cancel (e₂.trans e₁.symm)
      rw [he, ih j (by unfold j; omega) (by unfold j; omega)]
      congr 1
      unfold j
      omega

theorem triple_row_weight (p : ℕ → ZMod 2) (L : ℕ) (hp : 0 < rowWeight L p)
    (h : ∀ i, i + 2 < L → p i + p (i + 1) + p (i + 2) = 0) : L / 3 ≤ rowWeight L p :=
  by
  obtain ⟨i, hi, hn⟩ := (rowWeight_pos_iff L p).1 hp
  let a := i % 3
  have hh := period_three_of_zero_triples p L h
  have ha : p a ≠ 0 := by rw [← hh i hi]; exact hn
  let f (j : ℕ) := 3 * j + a
  have hinj : Function.Injective f := by
    intro u v huv
    unfold f at huv
    omega
  have hsub : (range (L / 3)).image f ⊆ (range L).filter (fun j => p j ≠ 0) :=
    by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have hk' := mem_range.mp hk
    have ha' : a < 3 := by unfold a; omega
    have hf : f k < L := by unfold f; omega
    have hv : p (f k) ≠ 0 :=
      by
      rw [hh _ hf, show f k % 3 = a by unfold f; omega]
      exact ha
    exact mem_filter.mpr ⟨mem_range.mpr hf, hv⟩
  simpa only [rowWeight, card_image_of_injective _ hinj, card_range] using card_le_card hsub

theorem rowWeight_le_triangle (N j : ℕ) (rows : ℕ → ℕ → ZMod 2) (hj : j ≤ N / 2) :
    rowWeight (rowWidth N j) (rows j) ≤ triangleWeight N rows := by
  exact
    single_le_sum (f := fun t => rowWeight (rowWidth N t) (rows t)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))

/-- The manuscript's linear lower weight bound for a nonzero open triangular word.
The local three-entry recurrence is the one induced by z=x²+x+1. -/
theorem triangle_linear_weight (N : ℕ) (rows : ℕ → ℕ → ZMod 2)
    (h₀ : 0 < rowWeight (N + 1) (rows 0))
    (hrec :
      ∀ j i,
        i < rowWidth N (j + 1) →
          rows (j + 1) i = rows j i + rows j (i + 1) + rows j (i + 2)) :
    N + 1 ≤ 16 * triangleWeight N rows :=
  by
  have hstart : 0 < rowWeight (rowWidth N 0) (rows 0) := by simpa [rowWidth] using h₀
  have hpos : 0 < triangleWeight N rows :=
    hstart.trans_le (rowWeight_le_triangle N 0 rows (Nat.zero_le _))
  by_cases hN : N < 16
  · omega
  let m := (N + 3) / 4
  by_cases hcase : ∃ j < m, rowWeight (rowWidth N j) (rows j) = 0
  · let k := Nat.find hcase
    have hk := Nat.find_spec hcase
    change k < m ∧ rowWeight (rowWidth N k) (rows k) = 0 at hk
    have hkpos : 0 < k := by
      by_contra h
      have hz : k = 0 := by omega
      rw [hz] at hk
      omega
    let j := k - 1
    have hkj : j + 1 = k := by unfold j; omega
    have hj : j ≤ N / 2 := by unfold j m at *; omega
    have hjp : 0 < rowWeight (rowWidth N j) (rows j) :=
      by
      have hmin : ¬(j < m ∧ rowWeight (rowWidth N j) (rows j) = 0) :=
        Nat.find_min hcase (by change j < k; omega)
      omega
    have ht : ∀ i, i + 2 < rowWidth N j → rows j i + rows j (i + 1) + rows j (i + 2) = 0 :=
      by
      intro i hi
      have hi' : i < rowWidth N (j + 1) := by unfold rowWidth at *; omega
      have hq :=
        row_eq_zero_of_weight_zero (rowWidth N k) (rows k) hk.2 i (by rwa [hkj] at hi')
      rw [← hrec j i hi', hkj, hq]
    have hb := triple_row_weight (rows j) (rowWidth N j) hjp ht
    have hb' := hb.trans (rowWeight_le_triangle N j rows hj)
    unfold rowWidth j m at *
    omega
  · have hsub : range m ⊆ range (N / 2 + 1) :=
      by
      intro k hk
      rw [mem_range] at *
      unfold m at hk
      omega
    have hsmall : ∑ j ∈ range m, rowWeight (rowWidth N j) (rows j) ≤ triangleWeight N rows :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hh : ∑ _j ∈ range m, (1 : ℕ) ≤ ∑ j ∈ range m, rowWeight (rowWidth N j) (rows j) :=
      by
      apply sum_le_sum
      intro j hj
      have hne : rowWeight (rowWidth N j) (rows j) ≠ 0 := fun he =>
        hcase ⟨j, mem_range.mp hj, he⟩
      omega
    have hm : m ≤ triangleWeight N rows := by simpa using hh.trans hsmall
    have hr : N + 1 ≤ 16 * m := by unfold m; omega
    exact hr.trans (Nat.mul_le_mul_left _ hm)

variable {K : Type*} [Field K]

/-- Actual open triangular readout ℓ(x^i z^j) rather than an abstract block code. -/
def triangleRows (x : K) (ell : K →+ ZMod 2) (j i : ℕ) : ZMod 2 :=
  ell (x ^ i * (zVar x) ^ j)

theorem triangleRows_recurrence (x : K) (ell : K →+ ZMod 2) (i j : ℕ) :
    triangleRows x ell (j + 1) i =
      triangleRows x ell j i + triangleRows x ell j (i + 1) + triangleRows x ell j (i + 2) :=
  by
  simp only [triangleRows, ← map_add]
  congr 1
  simp only [pow_succ, zVar]
  ring

/-- Linear weight bound for the native column word evaluated by a form with a live bottom row.
-/
theorem triangleRows_linear_weight (x : K) (ell : K →+ ZMod 2) (N : ℕ)
    (h : ∃ i ≤ N, ell (x ^ i) ≠ 0) : N + 1 ≤ 16 * triangleWeight N (triangleRows x ell) :=
  by
  obtain ⟨i, hi, hp⟩ := h
  exact
    triangle_linear_weight N _
      ((rowWeight_pos_iff _ _).2 ⟨i, by omega, by simpa [triangleRows] using hp⟩)
      (fun j i _ => triangleRows_recurrence x ell i j)

end
end U1.OpenFace
