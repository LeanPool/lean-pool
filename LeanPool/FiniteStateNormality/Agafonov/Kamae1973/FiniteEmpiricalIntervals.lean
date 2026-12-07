/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLawCalculus
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.FieldSimp

/-!
# Empirical laws on intervals and restricted start sets

The finite stage-painting proof of Kamae (1973), Theorem 3, p. 139, repeatedly
splits a prefix into an old prefix and a new interval, and compares empirical
laws obtained from nested finite sets of starting positions.  This file records
those exact finite identities and estimates.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The number of occurrences whose starting positions lie in the interval
`[a, a + T)`, with windows allowed to cross the interval endpoint, as in the
finite stage decomposition for Kamae (1973), Theorem 3, p. 139. -/
def intervalWordCount {C : Type*} [DecidableEq C]
    (x : ℕ → C) (a T : ℕ) (w : List C) : ℕ :=
  wordCount (fun i => x (a + i)) w T

/-- The empirical `n`-block law based on starts in `[a, a + T)`, used in the
stage-law comparison for Kamae (1973), Theorem 3, p. 139. -/
noncomputable def intervalEmpiricalLaw {C : Type*} [DecidableEq C]
    (x : ℕ → C) (a T n : ℕ) (w : Fin n → C) : ℝ :=
  (intervalWordCount x a T (List.ofFn w) : ℝ) / (T : ℝ)

/-- Count a word only at a prescribed finite set of starting positions, as in
the offset-selection step of the finite block-painting proof of Kamae (1973),
Theorem 3, p. 139. -/
def wordCountOnStarts {C : Type*} [DecidableEq C]
    (x : ℕ → C) (starts : Finset ℕ) (w : List C) : ℕ :=
  (starts.filter fun i =>
    prefixList (fun j => x (i + j)) w.length = w).card

/-- The empirical `n`-block law obtained from a finite set of starting
positions, used for restricted macroblock laws in Kamae (1973), Theorem 3,
p. 139. -/
noncomputable def empiricalLawOnStarts {C : Type*} [DecidableEq C]
    (x : ℕ → C) (starts : Finset ℕ) (n : ℕ) (w : Fin n → C) : ℝ :=
  (wordCountOnStarts x starts (List.ofFn w) : ℝ) / (starts.card : ℝ)

/-- Starting-position counts split exactly across two consecutive intervals.
This is the prefix-plus-stage identity in the finite block-painting proof of
Kamae (1973), Theorem 3, p. 139. -/
theorem wordCount_add_interval {C : Type*} [DecidableEq C]
    (x : ℕ → C) (w : List C) (a T : ℕ) :
    wordCount x w (a + T) =
      wordCount x w a + intervalWordCount x a T w := by
  unfold wordCount intervalWordCount
  rw [List.range_add, List.countP_append, List.countP_map]
  congr 1
  apply List.countP_congr
  intro i _
  simp only [Function.comp_apply, decide_eq_true_eq, prefixList, Nat.add_assoc]
  exact decide_eq_true_iff.symm

/-- Every coordinate of an interval empirical law is nonnegative.  This is the
finite-law positivity used in the stage estimates for Kamae (1973), Theorem 3,
p. 139. -/
theorem intervalEmpiricalLaw_nonneg {C : Type*} [DecidableEq C]
    (x : ℕ → C) (a T n : ℕ) (w : Fin n → C) :
    0 ≤ intervalEmpiricalLaw x a T n w := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- At every nonempty interval, the empirical masses of all words of a fixed
length sum to one.  This is the normalized interval law used in the finite
block-painting proof of Kamae (1973), Theorem 3, p. 139. -/
theorem intervalEmpiricalLaw_sum_eq_one {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) (a : ℕ) {T : ℕ} (hT : 0 < T) (n : ℕ) :
    ∑ w : Fin n → C, intervalEmpiricalLaw x a T n w = 1 := by
  simpa [intervalEmpiricalLaw, intervalWordCount, empiricalLaw] using
    empiricalLaw_sum_eq_one (fun i => x (a + i)) hT n

/-- Multiplying an empirical coordinate by its number of starts recovers the
corresponding occurrence count, including at the zero cutoff. -/
private theorem size_mul_empiricalLaw {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) :
    (N : ℝ) * empiricalLaw x N n w =
      (wordCount x (List.ofFn w) N : ℝ) := by
  by_cases hN : N = 0
  · subst N
    simp [empiricalLaw, wordCount]
  · unfold empiricalLaw
    field_simp [Nat.cast_ne_zero.mpr hN]

/-- Multiplying an interval empirical coordinate by the interval length
recovers its occurrence count, including for an empty interval. -/
private theorem size_mul_intervalEmpiricalLaw {C : Type*} [DecidableEq C]
    (x : ℕ → C) (a T n : ℕ) (w : Fin n → C) :
    (T : ℝ) * intervalEmpiricalLaw x a T n w =
      (intervalWordCount x a T (List.ofFn w) : ℝ) := by
  by_cases hT : T = 0
  · subst T
    simp [intervalEmpiricalLaw, intervalWordCount, wordCount]
  · unfold intervalEmpiricalLaw
    field_simp [Nat.cast_ne_zero.mpr hT]

/-- The empirical law at `a + T` is the convex combination of the old prefix
law and the new interval law, with Lean's totalized real division covering a
zero old prefix or zero new interval.  This is the exact stage decomposition
for Kamae (1973), Theorem 3, p. 139. -/
theorem empiricalLaw_add_interval {C : Type*}
    [Finite C] [DecidableEq C]
    (x : ℕ → C) (a T n : ℕ) (w : Fin n → C)
    (hTotal : 0 < a + T) :
    empiricalLaw x (a + T) n w =
      (a : ℝ) / (a + T : ℝ) * empiricalLaw x a n w +
      (T : ℝ) / (a + T : ℝ) * intervalEmpiricalLaw x a T n w := by
  let := Fintype.ofFinite C
  have htotalR : ((a + T : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hTotal)
  have hsumR : (a : ℝ) + (T : ℝ) ≠ 0 := by
    simpa only [Nat.cast_add] using htotalR
  change
    (wordCount x (List.ofFn w) (a + T) : ℝ) /
        ((a + T : ℕ) : ℝ) = _
  apply (div_eq_iff htotalR).2
  rw [add_mul]
  simp only [Nat.cast_add]
  field_simp [hsumR]
  rw [size_mul_empiricalLaw, size_mul_intervalEmpiricalLaw]
  exact_mod_cast wordCount_add_interval x (List.ofFn w) a T

/-- If both endpoint prefix laws are close to a target finite array, then the
law on the intervening nonempty interval is close with the explicit endpoint
coefficients.  This is the `T·Emp_I = (a+T)·Emp_{a+T} - a·Emp_a` estimate in
the finite block-painting proof of Kamae (1973), Theorem 3, p. 139. -/
theorem intervalLaw_lOne_le_of_endpoint_lOne {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) (n : ℕ) (q : (Fin n → C) → ℝ)
    (a : ℕ) {T : ℕ} (hT : 0 < T) :
    finiteLOne (intervalEmpiricalLaw x a T n) q ≤
      ((a + T : ℕ) : ℝ) / (T : ℝ) *
          finiteLOne (empiricalLaw x (a + T) n) q +
        (a : ℝ) / (T : ℝ) * finiteLOne (empiricalLaw x a n) q := by
  classical
  have hTotal : 0 < a + T := by omega
  have hTR : (T : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have hsumR : (a : ℝ) + (T : ℝ) ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos
      (Nat.cast_nonneg a) (Nat.cast_pos.mpr hT))
  have hcoefTotal :
      0 ≤ ((a + T : ℕ) : ℝ) / (T : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcoefPrefix :
      0 ≤ (a : ℝ) / (T : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpoint (w : Fin n → C) :
      |intervalEmpiricalLaw x a T n w - q w| ≤
        ((a + T : ℕ) : ℝ) / (T : ℝ) *
            |empiricalLaw x (a + T) n w - q w| +
          (a : ℝ) / (T : ℝ) * |empiricalLaw x a n w - q w| := by
    have hmix := empiricalLaw_add_interval x a T n w hTotal
    have hid :
        intervalEmpiricalLaw x a T n w - q w =
          ((a + T : ℕ) : ℝ) / (T : ℝ) *
              (empiricalLaw x (a + T) n w - q w) -
            (a : ℝ) / (T : ℝ) * (empiricalLaw x a n w - q w) := by
      simp only [Nat.cast_add]
      field_simp [hTR, hsumR] at hmix
      field_simp [hTR, hsumR]
      linarith
    rw [hid]
    calc
      |((a + T : ℕ) : ℝ) / (T : ℝ) *
            (empiricalLaw x (a + T) n w - q w) -
          (a : ℝ) / (T : ℝ) * (empiricalLaw x a n w - q w)| ≤
          |((a + T : ℕ) : ℝ) / (T : ℝ) *
            (empiricalLaw x (a + T) n w - q w)| +
          |(a : ℝ) / (T : ℝ) * (empiricalLaw x a n w - q w)| :=
        abs_sub _ _
      _ = ((a + T : ℕ) : ℝ) / (T : ℝ) *
            |empiricalLaw x (a + T) n w - q w| +
          (a : ℝ) / (T : ℝ) * |empiricalLaw x a n w - q w| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hcoefTotal,
          abs_of_nonneg hcoefPrefix]
  unfold finiteLOne
  calc
    (∑ w : Fin n → C,
        |intervalEmpiricalLaw x a T n w - q w|) ≤
        ∑ w : Fin n → C,
          (((a + T : ℕ) : ℝ) / (T : ℝ) *
              |empiricalLaw x (a + T) n w - q w| +
            (a : ℝ) / (T : ℝ) * |empiricalLaw x a n w - q w|) :=
      Finset.sum_le_sum (fun w _ => hpoint w)
    _ = ((a + T : ℕ) : ℝ) / (T : ℝ) *
          (∑ w : Fin n → C, |empiricalLaw x (a + T) n w - q w|) +
        (a : ℝ) / (T : ℝ) *
          (∑ w : Fin n → C, |empiricalLaw x a n w - q w|) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Word counts are monotone when the finite set of allowed starting positions
is enlarged. -/
private theorem wordCountOnStarts_mono {C : Type*} [DecidableEq C]
    (x : ℕ → C) {small large : Finset ℕ} (hsub : small ⊆ large)
    (w : List C) :
    wordCountOnStarts x small w ≤ wordCountOnStarts x large w := by
  unfold wordCountOnStarts
  apply Finset.card_le_card
  intro i hi
  have hip := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hsub hip.1, hip.2⟩

/-- Coordinates of a law on an arbitrary finite set of starts are
nonnegative. -/
private theorem empiricalLawOnStarts_nonneg {C : Type*} [DecidableEq C]
    (x : ℕ → C) (starts : Finset ℕ) (n : ℕ) (w : Fin n → C) :
    0 ≤ empiricalLawOnStarts x starts n w := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- At a fixed word length, the word counts partition any finite set of
starting positions. -/
private theorem sum_wordCountOnStarts {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) (starts : Finset ℕ) (n : ℕ) :
    ∑ w : Fin n → C, wordCountOnStarts x starts (List.ofFn w) =
      starts.card := by
  classical
  unfold wordCountOnStarts
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp [prefixList, List.ofFn_inj]

/-- On every nonempty finite set of starts, the empirical masses of all words
of a fixed length sum to one.  This is the restricted-start probability law in
the finite block-painting proof of Kamae (1973), Theorem 3, p. 139. -/
theorem empiricalLawOnStarts_sum_eq_one {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) {starts : Finset ℕ} (hstarts : starts.Nonempty)
    (n : ℕ) :
    ∑ w : Fin n → C, empiricalLawOnStarts x starts n w = 1 := by
  classical
  simp only [empiricalLawOnStarts, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hcount :
      (∑ w : Fin n → C,
        (wordCountOnStarts x starts (List.ofFn w) : ℝ)) =
        (starts.card : ℝ) := by
    rw [← Nat.cast_sum, sum_wordCountOnStarts]
  have hcard : (starts.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hstarts)
  rw [hcount]
  simpa only [div_eq_mul_inv] using (div_self hcard)

/-- The total number of word-count increments when starts are enlarged from
`small` to `large` is exactly the number of newly admitted starts. -/
private theorem sum_wordCountOnStarts_sub {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) {small large : Finset ℕ} (hsub : small ⊆ large)
    (n : ℕ) :
    (∑ w : Fin n → C,
      (wordCountOnStarts x large (List.ofFn w) -
        wordCountOnStarts x small (List.ofFn w))) =
      large.card - small.card := by
  classical
  have hsmall := sum_wordCountOnStarts x small n
  have hlarge := sum_wordCountOnStarts x large n
  have hdecomp :
      (∑ w : Fin n → C, wordCountOnStarts x large (List.ofFn w)) =
        (∑ w : Fin n → C, wordCountOnStarts x small (List.ofFn w)) +
          ∑ w : Fin n → C,
            (wordCountOnStarts x large (List.ofFn w) -
              wordCountOnStarts x small (List.ofFn w)) := by
    calc
      (∑ w : Fin n → C, wordCountOnStarts x large (List.ofFn w)) =
          ∑ w : Fin n → C,
            (wordCountOnStarts x small (List.ofFn w) +
              (wordCountOnStarts x large (List.ofFn w) -
                wordCountOnStarts x small (List.ofFn w))) := by
        apply Finset.sum_congr rfl
        intro w _
        have hle := wordCountOnStarts_mono x hsub (List.ofFn w)
        omega
      _ = (∑ w : Fin n → C,
              wordCountOnStarts x small (List.ofFn w)) +
            ∑ w : Fin n → C,
              (wordCountOnStarts x large (List.ofFn w) -
                wordCountOnStarts x small (List.ofFn w)) :=
        Finset.sum_add_distrib
  rw [hsmall, hlarge] at hdecomp
  omega

/-- Restricting a nonempty empirical law from `large` to a nonempty subset
`small` changes it in `L¹` by at most twice the relative number of deleted
starts.  This is the finite deletion estimate used for macroblock offsets in
Kamae (1973), Theorem 3, p. 139. -/
theorem empiricalLawOnStarts_lOne_le {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) {small large : Finset ℕ}
    (hsub : small ⊆ large) (hsmall : small.Nonempty)
    (hlarge : large.Nonempty) (n : ℕ) :
    finiteLOne (empiricalLawOnStarts x small n)
        (empiricalLawOnStarts x large n) ≤
      2 * (((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ)) := by
  classical
  have hcard : small.card ≤ large.card := Finset.card_le_card hsub
  have hspos : 0 < small.card := Finset.card_pos.mpr hsmall
  have hlpos : 0 < large.card := Finset.card_pos.mpr hlarge
  have hsR : (small.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hspos)
  have hlR : (large.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlpos)
  have hcoef :
      0 ≤ ((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpoint (w : Fin n → C) :
      |empiricalLawOnStarts x small n w -
          empiricalLawOnStarts x large n w| ≤
        ((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) *
            empiricalLawOnStarts x small n w +
          ((wordCountOnStarts x large (List.ofFn w) -
              wordCountOnStarts x small (List.ofFn w) : ℕ) : ℝ) /
            (large.card : ℝ) := by
    have hcount := wordCountOnStarts_mono x hsub (List.ofFn w)
    have hid :
        empiricalLawOnStarts x small n w -
            empiricalLawOnStarts x large n w =
          ((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) *
              empiricalLawOnStarts x small n w -
            ((wordCountOnStarts x large (List.ofFn w) -
                wordCountOnStarts x small (List.ofFn w) : ℕ) : ℝ) /
              (large.card : ℝ) := by
      unfold empiricalLawOnStarts
      rw [Nat.cast_sub hcard, Nat.cast_sub hcount]
      field_simp [hsR, hlR]
      ring
    rw [hid]
    have hleft :
        0 ≤ ((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) *
          empiricalLawOnStarts x small n w :=
      mul_nonneg hcoef (empiricalLawOnStarts_nonneg x small n w)
    have hright :
        0 ≤ ((wordCountOnStarts x large (List.ofFn w) -
              wordCountOnStarts x small (List.ofFn w) : ℕ) : ℝ) /
            (large.card : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc
      |((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) *
            empiricalLawOnStarts x small n w -
          ((wordCountOnStarts x large (List.ofFn w) -
              wordCountOnStarts x small (List.ofFn w) : ℕ) : ℝ) /
            (large.card : ℝ)| ≤
          |((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) *
            empiricalLawOnStarts x small n w| +
          |((wordCountOnStarts x large (List.ofFn w) -
              wordCountOnStarts x small (List.ofFn w) : ℕ) : ℝ) /
            (large.card : ℝ)| := abs_sub _ _
      _ = ((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) *
            empiricalLawOnStarts x small n w +
          ((wordCountOnStarts x large (List.ofFn w) -
              wordCountOnStarts x small (List.ofFn w) : ℕ) : ℝ) /
            (large.card : ℝ) := by
        rw [abs_of_nonneg hleft, abs_of_nonneg hright]
  have hextra :
      (∑ w : Fin n → C,
        ((wordCountOnStarts x large (List.ofFn w) -
          wordCountOnStarts x small (List.ofFn w) : ℕ) : ℝ)) =
        ((large.card - small.card : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, sum_wordCountOnStarts_sub x hsub n]
  unfold finiteLOne
  calc
    (∑ w : Fin n → C,
        |empiricalLawOnStarts x small n w -
          empiricalLawOnStarts x large n w|) ≤
        ∑ w : Fin n → C,
          (((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) *
              empiricalLawOnStarts x small n w +
            ((wordCountOnStarts x large (List.ofFn w) -
              wordCountOnStarts x small (List.ofFn w) : ℕ) : ℝ) /
              (large.card : ℝ)) :=
      Finset.sum_le_sum (fun w _ => hpoint w)
    _ = ((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) *
          (∑ w : Fin n → C, empiricalLawOnStarts x small n w) +
        (∑ w : Fin n → C,
          ((wordCountOnStarts x large (List.ofFn w) -
            wordCountOnStarts x small (List.ofFn w) : ℕ) : ℝ)) /
          (large.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    _ = ((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) * 1 +
        ((large.card - small.card : ℕ) : ℝ) / (large.card : ℝ) := by
      rw [empiricalLawOnStarts_sum_eq_one x hsmall n, hextra]
    _ = 2 * (((large.card - small.card : ℕ) : ℝ) /
        (large.card : ℝ)) := by
      ring

end Agafonov.Kamae1973
