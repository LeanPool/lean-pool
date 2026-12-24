/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TrianglePartitionStep

/-! # Triangle Partition Native -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Extract even and odd bottom coefficients of the exact parent triangle. -/
def splitParent {M : ℕ} (u : Child (2 * M + 3)) : Parent M :=
  ((fun i => u ⟨2 * i.val, by have := i.isLt; omega⟩),
    (fun i => u ⟨2 * i.val + 1, by have := i.isLt; omega⟩))

/-- Combine the two interleaved coefficient words into the native parent bottom row. -/
def joinParent {M : ℕ} (P : Parent M) : Child (2 * M + 3) := fun i => parentBottom P i.val

theorem joinParent_split {M : ℕ} (u : Child (2 * M + 3)) : joinParent (splitParent u) = u :=
  by
  funext i
  have hi := i.isLt
  by_cases h : i.val % 2 = 0
  · have hh : i.val / 2 < M + 2 := by omega
    simp only [joinParent, parentBottom, h, ite_true, finitelySupported, dite_eq_left hh,
      splitParent]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  · have hh : i.val / 2 < M + 2 := by omega
    simp only [joinParent, parentBottom, h, ite_false, finitelySupported, dite_eq_left hh,
      splitParent]
    congr 1
    apply Fin.ext
    dsimp only
    omega

theorem splitParent_join {M : ℕ} (P : Parent M) : splitParent (joinParent P) = P :=
  by
  apply Prod.ext <;> funext i
  · exact (parentBottom_even P i.val).trans (finitelySupported_in _ _ i)
  · exact (parentBottom_odd P i.val).trans (finitelySupported_in _ _ i)

/-- The parent interleaving is a bijection with standard triangular bottom words. -/
def parentInterleave (M : ℕ) : Parent M ≃ Child (2 * M + 3)
    where
  toFun := joinParent
  invFun := splitParent
  left_inv := splitParent_join
  right_inv := joinParent_split

theorem joinParent_zero (M : ℕ) : joinParent (0 : Parent M) = 0 :=
  by
  funext i
  simp [joinParent, parentBottom, finitelySupported]

theorem codeWeight_joinParent {M : ℕ} (P : Parent M) :
    codeWeight (joinParent P) = parentCodeWeight P :=
  by
  unfold codeWeight parentCodeWeight
  rw [triangleWeight_eq_grid, triangleWeight_eq_grid]
  apply sum_congr rfl
  intro p hp
  rw [decode_prefix _ (parentBottom P) (2 * M + 3) _ _ ((mem_triangleGrid _ _).1 hp)]
  intro k hk
  unfold finitelySupported
  rw [dite_eq_left (by omega : k < 2 * M + 3 + 1)]
  rfl

theorem partitionAtom_joinParent {M : ℕ} (P : Parent M) (τ : ℝ) :
    partitionAtom τ (joinParent P) = parentAtom τ P :=
  by
  have h : joinParent P = 0 ↔ P = 0 :=
    by
    rw [← joinParent_zero M]
    exact (parentInterleave M).injective.eq_iff
  simp only [partitionAtom, parentAtom, h, codeWeight_joinParent]

/-- Verified partition recurrence in the actual triangle size, with improved constants. -/
theorem trianglePartition_step (M : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) :
    trianglePartition (2 * M + 3) τ ≤
      8 * trianglePartition M (2 * τ) ^ 2 + 48 * trianglePartition M (3 * τ) +
        24 * Real.exp (-τ * ((2 * M + 4 : ℕ) : ℝ) / 16) :=
  by
  unfold trianglePartition at ⊢
  have he : (∑ u : Child (2 * M + 3), partitionAtom τ u) = ∑ P : Parent M, parentAtom τ P :=
    by
    symm
    exact
      Fintype.sum_equiv (parentInterleave M) (fun P => parentAtom τ P)
        (fun u => partitionAtom τ u) (fun P => (partitionAtom_joinParent P τ).symm)
  rw [he]
  exact parentPartition_step M τ hτ

theorem codeWeight_pos_of_nonzero {M : ℕ} (u : Child M) (h : u ≠ 0) : 0 < codeWeight u :=
  by
  have hu : ∃ i : Fin (M + 1), u i ≠ 0 := by
    by_contra q
    push Not at q
    exact h (funext q)
  obtain ⟨i, hi⟩ := hu
  have hw : 0 < rowWeight (rowWidth M 0) (decodeTriangleRow (finitelySupported u) 0) := by
    exact
      (rowWeight_pos_iff _ _).2
        ⟨i.val, by simpa [rowWidth] using i.isLt, by
          simpa [decodeTriangleRow, finitelySupported_in] using hi⟩
  exact hw.trans_le (rowWeight_le_triangle _ _ _ (Nat.zero_le _))

theorem trianglePartition_base (τ : ℝ) (hτ : 0 ≤ τ) :
    trianglePartition 1 τ ≤ 3 * Real.exp (-τ) := by
  classical
  have hv (u : Child 1) : partitionAtom τ u ≤ if u = 0 then 0 else Real.exp (-τ) :=
    by
    by_cases h : u = 0
    · simp [partitionAtom, h]
    · simp only [partitionAtom, h, ite_false]
      apply Real.exp_le_exp.mpr
      have e : (1 : ℝ) ≤ (codeWeight u : ℝ) := by
        exact_mod_cast (codeWeight_pos_of_nonzero u h)
      nlinarith [mul_le_mul_of_nonneg_left e hτ]
  have hm := sum_le_sum (s := (univ : Finset (Child 1))) (fun u _ => hv u)
  have hs : (∑ u : Child 1, if u = 0 then 0 else Real.exp (-τ)) = 3 * Real.exp (-τ) :=
    by
    have hh (u : Child 1) :
      (if u = 0 then (0 : ℝ) else Real.exp (-τ)) = if u ≠ 0 then Real.exp (-τ) else 0 := by
      by_cases hu : u = 0 <;> simp [hu]
    simp_rw [hh]
    rw [← sum_filter]
    have h : (univ : Finset (Child 1)).filter (fun u => u ≠ 0) = univ.erase 0 := by
      ext u
      simp
    rw [h, sum_const, card_erase_of_mem (mem_univ _), card_univ]
    simp [Child, Bit, ZMod.card, nsmul_eq_mul]
  rw [hs] at hm
  exact hm

theorem triangleRows_agree_decode {K : Type*} [Field K] (x : K) (ell : K →+ ZMod 2)
    (j i : ℕ) : triangleRows x ell j i = decodeTriangleRow (fun k => ell (x ^ k)) j i := by
  induction j generalizing i with
  | zero => simp [triangleRows, decodeTriangleRow]
  | succ j ih => rw [triangleRows_recurrence, decodeTriangleRow, ih, ih, ih]

end
end U1.OpenFace
