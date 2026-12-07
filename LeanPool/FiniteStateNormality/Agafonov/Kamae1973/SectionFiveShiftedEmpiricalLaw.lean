/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveEntropyContinuity
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shifted empirical block laws

Moving a fixed empirical window of starting positions by `s` changes its
finite block law by at most `2s/N` in finite `L¹`.  Entropy continuity then
removes this fixed boundary shift in the proof of Kamae (1973), Lemma 5.1,
pp. 147–148.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Shift a one-sided sequence by a fixed number of coordinates. -/
def shiftSequence {C : Type*}
    (x : ℕ → C) (s : ℕ) : ℕ → C :=
  fun i => x (s + i)

private def empiricalWindow {C : Type*}
    (x : ℕ → C) (i n : ℕ) : Fin n → C :=
  fun j => x (i + j.val)

private def windowHit {C : Type*} [DecidableEq C]
    (x : ℕ → C) (i n : ℕ) (w : Fin n → C) : ℕ :=
  if w = empiricalWindow x i n then 1 else 0

private def windowPointMass {C : Type*} [DecidableEq C]
    (x : ℕ → C) (i n : ℕ) (w : Fin n → C) : ℝ :=
  (windowHit x i n w : ℝ)

private theorem wordCount_ofFn_succ {C : Type*} [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (w : Fin n → C) (N : ℕ) :
    wordCount x (List.ofFn w) (N + 1) =
      wordCount x (List.ofFn w) N + windowHit x N n w := by
  simp [wordCount, List.range_succ, windowHit, prefixList, eq_comm]
  rfl

private theorem wordCount_eq_sum_windowHit
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (w : Fin n → C) (N : ℕ) :
    wordCount x (List.ofFn w) N =
      ∑ i ∈ Finset.range N, windowHit x i n w := by
  induction N with
  | zero => simp [wordCount]
  | succ N ih =>
      rw [wordCount_ofFn_succ, Finset.sum_range_succ, ih]

private theorem empiricalLaw_eq_pointMass_average
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) :
    empiricalLaw x N n w =
      (∑ i ∈ Finset.range N, windowPointMass x i n w) / (N : ℝ) := by
  unfold empiricalLaw
  apply congrArg (fun z : ℝ => z / (N : ℝ))
  simp only [windowPointMass]
  rw [← Nat.cast_sum, wordCount_eq_sum_windowHit]

private theorem windowPointMass_nonneg
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (i n : ℕ) (w : Fin n → C) :
    0 ≤ windowPointMass x i n w := by
  exact Nat.cast_nonneg _

private theorem windowPointMass_sum_eq_one
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (i n : ℕ) :
    ∑ w : Fin n → C, windowPointMass x i n w = 1 := by
  classical
  simp [windowPointMass, windowHit]

private theorem windowPointMass_shiftSequence
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (s i n : ℕ) :
    windowPointMass (shiftSequence x s) i n =
      windowPointMass x (s + i) n := by
  funext w
  have hwin :
      empiricalWindow (shiftSequence x s) i n = empiricalWindow x (s + i) n := by
    funext j
    exact congrArg x (Nat.add_assoc s i j.val).symm
  unfold windowPointMass windowHit
  rw [hwin]

private theorem sum_range_shift_succ_balance
    (f : ℕ → ℝ) (s N : ℕ) :
    f s + (∑ i ∈ Finset.range N, f (s + 1 + i)) =
      (∑ i ∈ Finset.range N, f (s + i)) + f (s + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        f s + ((∑ i ∈ Finset.range N, f (s + 1 + i)) +
            f (s + 1 + N)) =
          (f s + (∑ i ∈ Finset.range N, f (s + 1 + i))) +
            f (s + 1 + N) := (add_assoc _ _ _).symm
        _ = ((∑ i ∈ Finset.range N, f (s + i)) + f (s + N)) +
            f (s + 1 + N) := by rw [ih]
        _ = ((∑ i ∈ Finset.range N, f (s + i)) + f (s + N)) +
            f (s + Nat.succ N) := by
          have hindex : s + 1 + N = s + Nat.succ N := by omega
          rw [hindex]

private theorem empiricalLaw_shift_succ_sub
    {C : Type*} [Finite C] [DecidableEq C]
    (x : ℕ → C) (s n N : ℕ) (w : Fin n → C) :
    empiricalLaw (shiftSequence x (s + 1)) N n w -
        empiricalLaw (shiftSequence x s) N n w =
      (windowPointMass x (s + N) n w -
          windowPointMass x s n w) /
        (N : ℝ) := by
  let := Fintype.ofFinite C
  simp only [empiricalLaw_eq_pointMass_average]
  simp_rw [windowPointMass_shiftSequence]
  rw [← sub_div]
  apply congrArg (fun z : ℝ => z / (N : ℝ))
  have hbalance :=
    sum_range_shift_succ_balance
      (fun i => windowPointMass x i n w) s N
  linarith

private theorem windowPointMass_finiteLOne_le_two
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (i j n : ℕ) :
    finiteLOne (windowPointMass x i n) (windowPointMass x j n) ≤ 2 := by
  exact finiteLOne_le_two_of_probability
    (windowPointMass x i n) (windowPointMass x j n)
    (windowPointMass_nonneg x i n)
    (windowPointMass_nonneg x j n)
    (windowPointMass_sum_eq_one x i n)
    (windowPointMass_sum_eq_one x j n)

private theorem finiteLOne_empiricalLaw_shift_succ_eq
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (s n : ℕ) {N : ℕ} (hN : 0 < N) :
    finiteLOne
        (empiricalLaw (shiftSequence x (s + 1)) N n)
        (empiricalLaw (shiftSequence x s) N n) =
      finiteLOne
          (windowPointMass x (s + N) n)
          (windowPointMass x s n) /
        (N : ℝ) := by
  classical
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold finiteLOne
  calc
    (∑ w : Fin n → C,
        |empiricalLaw (shiftSequence x (s + 1)) N n w -
          empiricalLaw (shiftSequence x s) N n w|) =
      ∑ w : Fin n → C,
        |(windowPointMass x (s + N) n w -
            windowPointMass x s n w) / (N : ℝ)| := by
      apply Finset.sum_congr rfl
      intro w _
      rw [empiricalLaw_shift_succ_sub]
    _ = (∑ w : Fin n → C,
        |windowPointMass x (s + N) n w -
          windowPointMass x s n w|) / (N : ℝ) := by
      simp only [div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos hNreal]
      rw [← Finset.sum_mul]

private theorem finiteLOne_empiricalLaw_shift_succ_le
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (s n : ℕ) {N : ℕ} (hN : 0 < N) :
    finiteLOne
        (empiricalLaw (shiftSequence x (s + 1)) N n)
        (empiricalLaw (shiftSequence x s) N n) ≤
      2 / (N : ℝ) := by
  rw [finiteLOne_empiricalLaw_shift_succ_eq x s n hN]
  apply (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hN)).2
  exact windowPointMass_finiteLOne_le_two x (s + N) s n

/-- Moving the starting interval by `s` changes its empirical block law by at
most `2s/N` in finite `L¹`.  This is the fixed-boundary estimate in Kamae
(1973), Lemma 5.1, pp. 147–148. -/
theorem finiteLOne_empiricalLaw_shift_le
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (s n : ℕ) {N : ℕ} (hN : 0 < N) :
    finiteLOne
        (empiricalLaw (shiftSequence x s) N n)
        (empiricalLaw x N n) ≤
      2 * (s : ℝ) / (N : ℝ) := by
  induction s with
  | zero =>
      have hzero : shiftSequence x 0 = x := by
        funext i
        simp [shiftSequence]
      rw [hzero, finiteLOne_self]
      simp
  | succ s ih =>
      have hadj := finiteLOne_empiricalLaw_shift_succ_le x s n hN
      have htri :=
        finiteLOne_triangle
          (empiricalLaw (shiftSequence x (s + 1)) N n)
          (empiricalLaw (shiftSequence x s) N n)
          (empiricalLaw x N n)
      calc
        finiteLOne
            (empiricalLaw (shiftSequence x (Nat.succ s)) N n)
            (empiricalLaw x N n) ≤
          finiteLOne
              (empiricalLaw (shiftSequence x (s + 1)) N n)
              (empiricalLaw (shiftSequence x s) N n) +
            finiteLOne
              (empiricalLaw (shiftSequence x s) N n)
              (empiricalLaw x N n) := by
          simpa only [Nat.succ_eq_add_one] using htri
        _ ≤ 2 / (N : ℝ) + 2 * (s : ℝ) / (N : ℝ) :=
          add_le_add hadj ih
        _ = 2 * ((Nat.succ s : ℕ) : ℝ) / (N : ℝ) := by
          rw [Nat.cast_succ]
          ring

/-- For a fixed shift, the empirical block-law `L¹` error tends to zero.  This
is the boundary-removal limit in Kamae (1973), Lemma 5.1, pp. 147–148. -/
theorem finiteLOne_empiricalLaw_shift_tendsto_zero
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (s n : ℕ) :
    Filter.Tendsto
      (fun N =>
        finiteLOne
          (empiricalLaw (shiftSequence x s) N n)
          (empiricalLaw x N n))
      Filter.atTop (𝓝 0) := by
  have hbound :
      Filter.Tendsto
        (fun N : ℕ => (2 * (s : ℝ)) / (N : ℝ))
        Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := Metric.tendsto_nhds.mp hbound ε hε
  filter_upwards [hsmall, eventually_ge_atTop 1] with N hsmallN hN
  have hNpos : 0 < N := Nat.zero_lt_one.trans_le hN
  have hle := finiteLOne_empiricalLaw_shift_le x s n hNpos
  have hnonneg := finiteLOne_nonneg
    (empiricalLaw (shiftSequence x s) N n) (empiricalLaw x N n)
  have hboundNonneg :
      (0 : ℝ) ≤ 2 * (s : ℝ) / (N : ℝ) := by
    exact div_nonneg
      (mul_nonneg (by norm_num) (Nat.cast_nonneg s))
      (Nat.cast_nonneg N)
  rw [Real.dist_eq, sub_zero] at hsmallN ⊢
  rw [abs_of_nonneg hnonneg]
  have hboundLt : 2 * (s : ℝ) / (N : ℝ) < ε := by
    simpa [abs_of_nonneg hboundNonneg] using hsmallN
  exact hle.trans_lt hboundLt

private theorem eventually_empiricalLaw_probability
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (n : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      IsFiniteProbabilityLaw (empiricalLaw x N n) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : 0 < N := Nat.zero_lt_one.trans_le hN
  exact ⟨empiricalLaw_nonneg x N n,
    empiricalLaw_sum_eq_one x hNpos n⟩

/-- A fixed shift changes empirical Shannon entropy by a quantity tending to
zero.  This is the entropy-continuity boundary step in Kamae (1973), Lemma
5.1, pp. 147–148. -/
theorem finiteLawEntropy_shift_sub_tendsto_zero
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (s n : ℕ) :
    Filter.Tendsto
      (fun N =>
        finiteLawEntropy
            (empiricalLaw (shiftSequence x s) N n) -
          finiteLawEntropy (empiricalLaw x N n))
      Filter.atTop (𝓝 0) := by
  exact tendsto_finiteLawEntropy_sub_zero_of_lOne
    (eventually_empiricalLaw_probability (shiftSequence x s) n)
    (eventually_empiricalLaw_probability x n)
    (finiteLOne_empiricalLaw_shift_tendsto_zero x s n)

end

end Agafonov.Kamae1973
