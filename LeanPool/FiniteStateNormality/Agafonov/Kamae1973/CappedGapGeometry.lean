/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectorCounts
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Interval

/-!
# Capped-gap geometry

Exact selector gaps, finite capped gaps, and return spans for the finite-alphabet
proof of Kamae (1973), statement (4.9), pp. 142–147.  The finite rearrangement
below is the return-span identity used in the entropy-transfer argument.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The gap between two successive selected positions. -/
def selectorGap (τ : ℕ → ℕ) (j : ℕ) : ℕ :=
  τ (j + 1) - τ j

/-- The physical span of the next `m` selector gaps from selected index `j`. -/
def selectorSpan (τ : ℕ → ℕ) (j m : ℕ) : ℕ :=
  τ (j + m) - τ j

/-- A selector gap capped at `L`, represented in the finite alphabet `Fin (L + 1)`. -/
def cappedGap (τ : ℕ → ℕ) (L j : ℕ) : Fin (L + 1) :=
  ⟨min (selectorGap τ j) L, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The block of `m` consecutive capped gaps beginning at selected index `j`. -/
def cappedGapBlock (τ : ℕ → ℕ) (L j m : ℕ) : Fin m → Fin (L + 1) :=
  fun r => cappedGap τ L (j + r.val)

/-- Strict increase makes every selector gap positive, as used in the capped-gap
encoding for Kamae (1973), statement (4.9), pp. 142–147. -/
theorem selectorGap_pos (τ : ℕ → ℕ) (hτ : StrictMono τ) (j : ℕ) :
    0 < selectorGap τ j := by
  unfold selectorGap
  exact Nat.sub_pos_of_lt (hτ (Nat.lt_succ_self j))

/-- The value of a capped gap is the minimum of the exact gap and the cap. -/
theorem cappedGap_val (τ : ℕ → ℕ) (L j : ℕ) :
    (cappedGap τ L j).val = min (selectorGap τ j) L := by
  rfl

/-- With a positive cap and a strictly increasing selector, every capped gap lies
between one and the cap, as required by the finite return-time alphabet in
Kamae (1973), statement (4.9), pp. 142–147. -/
theorem cappedGap_mem_Icc (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {L : ℕ} (hL : 0 < L) (j : ℕ) :
    (cappedGap τ L j).val ∈ Set.Icc 1 L := by
  change 1 ≤ min (selectorGap τ j) L ∧ min (selectorGap τ j) L ≤ L
  constructor
  · exact le_min
      (Nat.succ_le_iff.mpr (selectorGap_pos τ hτ j)) hL
  · exact min_le_right _ _

/-- A return span is the telescoping sum of its successive selector gaps.  This is
the finite span identity in the proof of Kamae (1973), statement (4.9),
pp. 142–147. -/
theorem selectorSpan_eq_sum_gap (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (j m : ℕ) :
    selectorSpan τ j m = ∑ r ∈ Finset.range m, selectorGap τ (j + r) := by
  induction m with
  | zero =>
      simp [selectorSpan]
  | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      unfold selectorSpan selectorGap
      have hjm : τ j ≤ τ (j + m) := hτ.monotone (by omega)
      have hmnext : τ (j + m) ≤ τ (j + (m + 1)) :=
        (hτ (by omega)).le
      have hidx : j + (m + 1) = j + m + 1 := rfl
      simp only [hidx] at hmnext ⊢
      omega

/-- Summing length-`m` return spans over the first `N` selected starts rearranges
to the difference of two boundary sums.  This is the finite rearrangement used
in the entropy-transfer proof of Kamae (1973), statement (4.9), pp. 142–147. -/
theorem sum_selectorSpan (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (N m : ℕ) :
    (∑ j ∈ Finset.range N, selectorSpan τ j m) =
      ∑ r ∈ Finset.range m, (τ (N + r) - τ r) := by
  calc
    (∑ j ∈ Finset.range N, selectorSpan τ j m) =
        ∑ j ∈ Finset.range N,
          ∑ r ∈ Finset.range m, selectorGap τ (j + r) := by
      apply Finset.sum_congr rfl
      intro j _
      exact selectorSpan_eq_sum_gap τ hτ j m
    _ = ∑ r ∈ Finset.range m,
          ∑ j ∈ Finset.range N, selectorGap τ (j + r) := by
      rw [Finset.sum_comm]
    _ = ∑ r ∈ Finset.range m, (τ (N + r) - τ r) := by
      apply Finset.sum_congr rfl
      intro r _
      calc
        (∑ j ∈ Finset.range N, selectorGap τ (j + r)) =
            ∑ j ∈ Finset.range N, selectorGap τ (r + j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.add_comm j r]
        _ = selectorSpan τ r N :=
          (selectorSpan_eq_sum_gap τ hτ r N).symm
        _ = τ (N + r) - τ r := by
          rw [selectorSpan, Nat.add_comm r N]

/-- A strictly increasing map from the naturals dominates the identity.  This is
the elementary growth fact used for selector positions in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem nat_le_tau (τ : ℕ → ℕ) (hτ : StrictMono τ) (n : ℕ) :
    n ≤ τ n := by
  induction n with
  | zero =>
      exact Nat.zero_le _
  | succ n ih =>
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt ih (hτ (Nat.lt_succ_self n)))

end Agafonov.Kamae1973
