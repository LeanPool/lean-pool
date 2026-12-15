/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockFamilyDefs
public import Mathlib.Analysis.Subadditive
public import Mathlib.Tactic.Linarith

/-!
# Sliding empirical block laws

For a sequence over a finite alphabet and a cutoff `N > 0`, the empirical `n`-block law over
the starts `i < N` is a probability law, is exactly prefix consistent, and is shift consistent
up to an error `1/N`; the generic sliding count agrees with the existing `blockCount` on
`Fin b`. Also Fekete's lemma in the form used for entropy rates: for a nonnegative subadditive
sequence, `a (k+1) / (k+1)` tends to the infimum of these ratios.
-/

@[expose] public section




namespace Agafonov

open Filter Topology
open scoped BigOperators

private def windowAt {C : Type*} (x : ℕ → C) (i n : ℕ) : Fin n → C :=
  fun j => x (i + j)

private def hitAt {C : Type*} [DecidableEq C] (x : ℕ → C)
    {n : ℕ} (w : Fin n → C) (i : ℕ) : ℕ :=
  if w = windowAt x i n then 1 else 0

private theorem wordCount_ofFn_succ {C : Type*} [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (w : Fin n → C) (N : ℕ) :
    wordCount x (List.ofFn w) (N + 1) =
      wordCount x (List.ofFn w) N + hitAt x w N := by
  simp [wordCount, List.range_succ, hitAt, prefixList, eq_comm]; rfl

private theorem windowAt_snoc {C : Type*} (x : ℕ → C) (i n : ℕ) :
    windowAt x i (n + 1) = Fin.snoc (windowAt x i n) (x (i + n)) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [windowAt]
  · simp [windowAt]

private theorem windowAt_cons {C : Type*} (x : ℕ → C) (i n : ℕ) :
    windowAt x i (n + 1) = Fin.cons (x i) (windowAt x (i + 1) n) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [windowAt]
  · simp [windowAt, Nat.add_comm, Nat.add_left_comm]

private theorem sum_hitAt_snoc {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (w : Fin n → C) (i : ℕ) :
    ∑ c : C, hitAt x (Fin.snoc w c) i = hitAt x w i := by
  classical
  by_cases hw : w = windowAt x i n
  · subst w
    simp [hitAt, windowAt_snoc]
  · simp [hitAt, windowAt_snoc, hw]

private theorem sum_hitAt_cons {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (w : Fin n → C) (i : ℕ) :
    ∑ c : C, hitAt x (Fin.cons c w) i = hitAt x w (i + 1) := by
  classical
  by_cases hw : w = windowAt x (i + 1) n
  · subst w
    simp [hitAt, windowAt_cons]
  · simp [hitAt, windowAt_cons, hw]

private theorem sum_wordCount_all {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) :
    ∑ w : Fin n → C, wordCount x (List.ofFn w) N = N := by
  classical
  induction N with
  | zero => simp [wordCount]
  | succ N ih =>
      simp_rw [wordCount_ofFn_succ]
      rw [Finset.sum_add_distrib, ih]
      simp [hitAt]

private theorem sum_wordCount_snoc {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N : ℕ) {n : ℕ} (w : Fin n → C) :
    ∑ c : C, wordCount x (List.ofFn (Fin.snoc w c)) N =
      wordCount x (List.ofFn w) N := by
  classical
  induction N with
  | zero => simp [wordCount]
  | succ N ih =>
      simp_rw [wordCount_ofFn_succ]
      rw [Finset.sum_add_distrib, ih, sum_hitAt_snoc]

private theorem sum_wordCount_cons_balance {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N : ℕ) {n : ℕ} (w : Fin n → C) :
    (∑ c : C, wordCount x (List.ofFn (Fin.cons c w)) N) + hitAt x w 0 =
      wordCount x (List.ofFn w) N + hitAt x w N := by
  classical
  induction N with
  | zero => simp [wordCount]
  | succ N ih =>
      simp_rw [wordCount_ofFn_succ]
      rw [Finset.sum_add_distrib, sum_hitAt_cons]
      omega

/-- The generic decidable-equality sliding count is the existing finite-alphabet count. -/
theorem wordCount_fin_eq_blockCount {b : ℕ} (x : ℕ → Fin b)
    (w : List (Fin b)) (N : ℕ) :
    wordCount x w N = blockCount x w N := by
  unfold wordCount blockCount
  apply congrArg (fun p : ℕ → Bool => (List.range N).countP p)
  funext i
  rw [Bool.eq_iff_iff]
  simp

/-- Every empirical block mass is nonnegative. -/
theorem empiricalLaw_nonneg {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) :
    0 ≤ empiricalLaw x N n w := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- At every positive cutoff, the empirical masses of all words of a fixed length sum to one. -/
theorem empiricalLaw_sum_eq_one {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    ∑ w : Fin n → C, empiricalLaw x N n w = 1 := by
  classical
  simp only [empiricalLaw, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hcount :
      (∑ w : Fin n → C, (wordCount x (List.ofFn w) N : ℝ)) = (N : ℝ) := by
    rw [← Nat.cast_sum, sum_wordCount_all x N n]
  have hNreal : (N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [hcount]
  simpa only [div_eq_mul_inv] using (div_self hNreal)

/-- Summing empirical extensions by a last letter exactly recovers the shorter empirical law. -/
theorem empiricalLaw_prefix_consistent {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) :
    ∑ c : C, empiricalLaw x N (n + 1) (Fin.snoc w c) =
      empiricalLaw x N n w := by
  classical
  simp only [empiricalLaw, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hcount :
      (∑ c : C, (wordCount x (List.ofFn (Fin.snoc w c)) N : ℝ)) =
        (wordCount x (List.ofFn w) N : ℝ) := by
    rw [← Nat.cast_sum, sum_wordCount_snoc x N w]
  rw [hcount]

/-- Summing empirical extensions by a first letter changes only the two boundary starts. -/
theorem empiricalLaw_shift_error {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {N : ℕ} (hN : 0 < N) (n : ℕ) (w : Fin n → C) :
    |∑ c : C, empiricalLaw x N (n + 1) (Fin.cons c w) -
        empiricalLaw x N n w| ≤ 1 / (N : ℝ) := by
  classical
  let S : ℕ := ∑ c : C, wordCount x (List.ofFn (Fin.cons c w)) N
  have hbalance :
      S + hitAt x w 0 = wordCount x (List.ofFn w) N + hitAt x w N := by
    simpa [S] using sum_wordCount_cons_balance x N w
  have hbalanceReal :
      (S : ℝ) + (hitAt x w 0 : ℝ) =
        (wordCount x (List.ofFn w) N : ℝ) + (hitAt x w N : ℝ) := by
    simpa using congrArg (fun t : ℕ => (t : ℝ)) hbalance
  have hzeroNonneg : 0 ≤ (hitAt x w 0 : ℝ) := by
    by_cases hw : w = windowAt x 0 n <;> simp [hitAt, hw]
  have hlastNonneg : 0 ≤ (hitAt x w N : ℝ) := by
    by_cases hw : w = windowAt x N n <;> simp [hitAt, hw]
  have hzeroLe : (hitAt x w 0 : ℝ) ≤ 1 := by
    by_cases hw : w = windowAt x 0 n <;> simp [hitAt, hw]
  have hlastLe : (hitAt x w N : ℝ) ≤ 1 := by
    by_cases hw : w = windowAt x N n <;> simp [hitAt, hw]
  have hdiff :
      |(S : ℝ) - (wordCount x (List.ofFn w) N : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hsum :
      (∑ c : C, (wordCount x (List.ofFn (Fin.cons c w)) N : ℝ)) = (S : ℝ) := by
    simp [S]
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [empiricalLaw, div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum, ← sub_mul, abs_mul, abs_inv, abs_of_pos hNreal]
  exact mul_le_mul_of_nonneg_right hdiff (le_of_lt (inv_pos.mpr hNreal))

/-- Fekete's lemma for nonnegative real subadditive sequences, indexed by positive lengths. -/
theorem tendsto_div_of_subadditive (a : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ a n) (hsub : ∀ m n, a (m + n) ≤ a m + a n) :
    Filter.Tendsto (fun k : ℕ => a (k + 1) / ((k + 1 : ℕ) : ℝ))
      Filter.atTop
      (nhds (⨅ k : ℕ, a (k + 1) / ((k + 1 : ℕ) : ℝ))) := by
  let h : Subadditive a := hsub
  have hbdd : BddBelow (Set.range fun n : ℕ => a n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨n, rfl⟩
    exact div_nonneg (h0 n) (Nat.cast_nonneg n)
  have ht :
      Tendsto (fun k : ℕ => a (k + 1) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 h.lim) := by
    exact (tendsto_add_atTop_iff_nat
      (f := fun n : ℕ => a n / (n : ℝ)) 1).2 (h.tendsto_lim hbdd)
  have hbddShift :
      BddBelow (Set.range fun k : ℕ => a (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨k, rfl⟩
    exact div_nonneg (h0 (k + 1)) (Nat.cast_nonneg (k + 1))
  have hlim :
      h.lim = ⨅ k : ℕ, a (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    apply le_antisymm
    · refine le_ciInf fun k => ?_
      exact h.lim_le_div hbdd (Nat.add_one_ne_zero k)
    · rw [Subadditive.lim]
      refine le_csInf ?_ ?_
      · exact ⟨a 1 / (1 : ℝ), ⟨1, by simp, by simp⟩⟩
      · rintro y ⟨n, hn, rfl⟩
        cases n with
        | zero => simp at hn
        | succ k =>
            simpa only [Nat.succ_eq_add_one] using (ciInf_le hbddShift k)
  rw [← hlim]
  exact ht

end Agafonov
