/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenFrequency
public import LeanPool.FiniteStateNormality.Agafonov.WeightedProduct
public import Mathlib.Data.Nat.ModEq

/-!
# Niven Window Counting
-/

@[expose] public section
namespace Agafonov
open scoped BigOperators

theorem prefixList_subwindow {b : ℕ} (x : ℕ → Fin b) (t i k : ℕ) (h : i + k ≤ t) :
    ((prefixList x t).drop i).take k = prefixList (fun j => x (i + j)) k := by
  have ht : t = i + (k + (t - (i + k))) := by omega
  rw [ht, prefix_add]
  simp only [List.drop_append, prefix_length, Nat.sub_self,
    List.drop_zero]
  rw [prefix_add]
  have hd : (prefixList x i).drop i = [] := by
    simpa only [prefix_length] using (show (prefixList x i).drop (prefixList x i).length =
      [] from List.drop_length)
  rw [hd, List.nil_append]
  simpa only [prefix_length] using (show ((prefixList (fun j => x (i +
    j)) k) ++ (prefixList (fun j => x (i + (k + j))) (t - (i + k)))).take (prefixList (fun j =>
      x (i + j)) k).length = prefixList (fun j => x (i + j)) k from List.take_left)

theorem exists_local_phase {k s : ℕ} (hs : s < k) (i : ℕ) :
    ∃ r : ℕ, r < k ∧ ∀ j : ℕ, (i + j) % k = s ↔ j % k = r := by
  have hk : 0 < k := by omega
  let r₀ := s + k - i % k
  let r := r₀ % k
  have hi : i % k < k := Nat.mod_lt i hk
  have he : i % k + r₀ = s + k := by dsimp [r₀]; omega
  have hr : (i + r) % k = s := by
    calc
      (i + r) % k = (i % k + r₀) % k := by
        dsimp [r]
        simp only [Nat.add_mod, Nat.mod_mod]
      _ = (s + k) % k := by rw [he]
      _ = s := by simp [Nat.mod_eq_of_lt hs]
  refine ⟨r, Nat.mod_lt r₀ hk, fun j => ?_⟩
  constructor
  · intro hj
    have heq : Nat.ModEq k (i + j) (i + r) := by exact hj.trans hr.symm
    have hc := heq.add_left_cancel' i
    change j % k = r % k at hc
    rw [Nat.mod_eq_of_lt (Nat.mod_lt r₀ hk)] at hc
    exact hc
  · intro hj
    rw [Nat.add_mod, hj]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.mod_lt r₀ hk)] at hr
    exact hr

/-- A subinterval sum is bounded by the containing nonnegative sum. -/
theorem sum_shift_le (F : ℕ → ℕ) (n L j : ℕ) (hj : j ≤ L) :
    (∑ i ∈ Finset.range n, F (i + j)) ≤ ∑ i ∈ Finset.range (n + L), F i := by
  have h₁ : (∑ i ∈ Finset.range n, F (j + i)) ≤ ∑ i ∈ Finset.range (j + n), F i := by
    rw [Finset.sum_range_add]
    omega
  have h₂ : (∑ i ∈ Finset.range (j + n), F i) ≤ ∑ i ∈ Finset.range (n + L), F i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  simpa only [Nat.add_comm] using le_trans h₁ h₂

/-- Every occurrence belongs to at most L of the n windows. -/
theorem sum_sliding_windows_le (F : ℕ → ℕ) (n L : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range L, F (i + j)) ≤
      L * ∑ i ∈ Finset.range (n + L), F i := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range (n + L), F i := by
      apply Finset.sum_le_sum
      intro j hj
      exact sum_shift_le F n L j (le_of_lt (Finset.mem_range.mp hj))
    _ = _ := by simp

/-- A fully contained list window has the exact existing stream occurrence indicator. -/
theorem finiteBlockIndicator_prefix {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (t j : ℕ) (hj : j + w.length ≤ t) :
    finiteBlockIndicator w (prefixList x t) j = blockIndicator x w j := by
  simp only [finiteBlockIndicator, blockIndicator, prefixList_subwindow x t j w.length hj]
  simp

/-- The local phase changes with the window start; its choice is recorded explicitly. -/
theorem exists_finiteResidueCount_window {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (hw : 0 < w.length) (t : ℕ) (_ht : w.length ≤ t) {s : ℕ} (hs : s < w.length) (i : ℕ) :
    ∃ r : ℕ, r < w.length ∧
      finiteResidueCount w (prefixList (fun a => x (i + a)) t) r =
        ∑ j ∈ Finset.range (t - (w.length - 1)),
          if (i + j) % w.length = s then blockIndicator x w (i + j) else 0 := by
  obtain ⟨r, hr, he⟩ := exists_local_phase hs i
  refine ⟨r, hr, ?_⟩
  simp only [finiteResidueCount, prefix_length]
  apply Finset.sum_congr rfl
  intro j hj
  have hjt : j + w.length ≤ t := by have := Finset.mem_range.mp hj; omega
  rw [finiteBlockIndicator_prefix _ w t j hjt]
  simp only [← he j]
  simp only [blockIndicator, Nat.add_assoc]

/-- Repaired equation (18): one common observable dominated by every phase can be
summed over all sliding windows, despite the varying local phase. -/
theorem sliding_observable_le_residue {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (hw : 0 < w.length) (t : ℕ) (ht : w.length ≤ t) (F : List (Fin b) → ℝ)
    (hF : ∀ u : List (Fin b), u.length = t → ∀ r : ℕ, r < w.length →
      F u ≤ (finiteResidueCount w u r : ℝ)) {s : ℕ} (hs : s < w.length) (n : ℕ) :
    (∑ i ∈ Finset.range n, F (prefixList (fun a => x (i + a)) t)) ≤
      ((t - (w.length - 1) : ℕ) : ℝ) *
        ((residueBlockCount x w s n : ℝ) + (t - (w.length - 1) : ℕ)) := by
  let L := t - (w.length - 1)
  have hlocal (i : ℕ) : F (prefixList (fun a => x (i + a)) t) ≤
      ((∑ j ∈ Finset.range L,
        if (i + j) % w.length = s then blockIndicator x w (i + j) else 0 : ℕ) : ℝ) := by
    obtain ⟨r, hr, he⟩ := exists_finiteResidueCount_window x w hw t ht hs i
    simpa only [he] using hF (prefixList (fun a => x (i + a)) t) (prefix_length _ _) r hr
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range n) => hlocal i)
  have hdouble := sum_sliding_windows_le
    (fun i => if i % w.length = s then blockIndicator x w i else 0) n L
  have hdoubleR :
      ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range L,
        if (i + j) % w.length = s then blockIndicator x w (i + j) else 0 : ℕ) : ℝ) ≤
        L * (residueBlockCount x w s (n + L) : ℝ) := by exact_mod_cast hdouble
  have hgap := (residueBlockCount_gap x w s n (n + L) (by omega)).2
  have hgapR : (residueBlockCount x w s (n + L) : ℝ) ≤ residueBlockCount x w s n + L := by
    exact_mod_cast (show residueBlockCount x w s (n + L) ≤ residueBlockCount x w s n +
      L by simpa using hgap)
  simp only [Nat.cast_sum] at hdoubleR hsum
  exact le_trans hsum (le_trans hdoubleR (mul_le_mul_of_nonneg_left hgapR (by positivity)))

end Agafonov
