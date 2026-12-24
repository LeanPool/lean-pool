/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanFutureWord
import Mathlib.Tactic

/-! # Pitman canonical future endpoint -/

@[expose] public section

open Set
open scoped NNReal

namespace PathLaws.DL

/-- BBO (5.3): Q at a time depends only on the input on the preceding interval. -/
theorem futureWordQ_congr_on {n : ℕ} (T : ℝ≥0) (p q : Fin n)
    (f g : Fin n → NonnegativePath)
    (h : ∀ j s, s ≤ T → f j s = g j s) (j : Fin n) (t : ℝ≥0) (ht : t ≤ T) :
    futureWordQ p q f j t = futureWordQ p q g j t := by
  -- Compare attained gap minima using agreement throughout the interval.
  obtain ⟨s, hs, hf, hfs⟩ := runningGapMinimum_attained (f q) (f p) t
  obtain ⟨u, hu, hg, hgu⟩ := runningGapMinimum_attained (g q) (g p) t
  have hmin : runningGapMinimum (f q) (f p) t =
      runningGapMinimum (g q) (g p) t := by
    have h1 := hfs u hu
    have h2 := hgu s hs
    rw [h q u (le_trans hu.2 ht), h p u (le_trans hu.2 ht)] at h1
    rw [← h q s (le_trans hs.2 ht), ← h p s (le_trans hs.2 ht)] at h2
    rw [hf, hg]
    linarith
  -- The swapped coordinate and running minimum both agree.
  simp only [futureWordQ, ContinuousMap.coe_mk, hmin, h _ _ ht]

/-- BBO (5.4): recursively apply the finite future operations in the canonical
conjugated-root order, with the first operation outermost. -/
noncomputable def futureWordDAction {n : ℕ} (T : ℝ≥0) (σ : Equiv.Perm (Fin n)) :
    List ℕ → (Fin n → NonnegativePath) → Fin n → NonnegativePath
  | [], f => f
  | i :: w, f => if h : i + 1 < n then
      futureWordD T (σ ⟨i, by omega⟩) (σ ⟨i + 1, h⟩)
        (futureWordDAction T ((futureWordFinSwap n i).trans σ) w f)
    else futureWordDAction T σ w f

/-- BBO (5.4): every nonempty future word starts at zero. -/
theorem futureWordDAction_zero {n : ℕ} (T : ℝ≥0) (σ : Equiv.Perm (Fin n))
    (w : List ℕ) (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    ∀ j, futureWordDAction T σ w f j 0 = 0 := by
  -- Each outer D starts at zero; invalid indices are skipped.
  induction w generalizing σ with
  | nil => exact hzero
  | cons i w ih =>
    by_cases h : i + 1 < n
    · simp only [futureWordDAction, dite_eq_left h]
      exact futureWordD_zero T _ _ _
    · simpa only [futureWordDAction, dite_eq_right h] using ih σ

/-- BBO (5.3)–(5.4): a finite D word is the increment-reversal conjugate
of the Q word on the compact horizon. -/
theorem futureWordDAction_reverse {n : ℕ} (T : ℝ≥0) (σ : Equiv.Perm (Fin n))
    (w : List ℕ) (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0)
    (j : Fin n) (t : ℝ≥0) (ht : t ≤ T) :
    futureWordDAction T σ w f j t =
      futureWordReverse T (futureWordQAction σ w (futureWordReverse T f)) j t := by
  -- Induct through the word, cancelling the intermediate reversals on [0,T].
  induction w generalizing σ j t with
  | nil =>
    simpa only [futureWordDAction, futureWordQAction] using
      (futureWordReverse_involutive_on T t ht f hzero j).symm
  | cons i w ih =>
    by_cases hi : i + 1 < n
    · simp only [futureWordDAction, futureWordQAction, dite_eq_left hi]
      let τ := (futureWordFinSwap n i).trans σ
      let g := futureWordQAction τ w (futureWordReverse T f)
      have hgzero : ∀ k, g k 0 = 0 := by
        have hz : ∀ k, futureWordReverse T f k 0 = 0 := by
          intro k
          simp [futureWordReverse]
        intro k
        dsimp only [g]
        rw [(futureWordQAction_eq w τ _ hz).1]
        exact (futureWordQAction_eq w τ _ hz).2 (τ.symm k)
      have hinner : ∀ k s, s ≤ T →
          futureWordReverse T (futureWordDAction T τ w f) k s = g k s := by
        intro k s hs
        simp only [futureWordReverse, ContinuousMap.coe_mk]
        rw [ih τ k T le_rfl, ih τ k (T - s) tsub_le_self]
        exact futureWordReverse_involutive_on T s hs g hgzero k
      have hQ := fun s (hs : s ≤ T) =>
        futureWordQ_congr_on T (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩)
          (futureWordReverse T (futureWordDAction T τ w f)) g hinner j s hs
      simp only [futureWordD, futureWordReverse, ContinuousMap.coe_mk]
      rw [hQ T le_rfl, hQ (T - t) tsub_le_self]
    · simpa only [futureWordDAction, futureWordQAction, dite_eq_right hi] using ih σ j t ht

/-- BBO §5.3: the canonical future word has the terminal endpoint of the
canonical Pitman action on the original zero-start path. -/
theorem futureWordDAction_canonical_endpoint (n : ℕ) (T : ℝ≥0)
    (f : Fin (n + 1) → NonnegativePath) (hzero : ∀ j, f j 0 = 0)
    (j : Fin (n + 1)) :
    futureWordDAction T (Equiv.refl _) (pitmanCanonicalWord (n + 1)).reverse f j T =
      pitmanCanonicalAction f j T := by
  -- The Q factorization turns the reversed source into the canonical action.
  have hz : ∀ k, futureWordReverse T f k 0 = 0 := by
    intro k
    simp [futureWordReverse]
  have hq := futureWordQAction_eq (pitmanCanonicalWord (n + 1)).reverse
    (Equiv.refl _) (futureWordReverse T f) hz
  rw [futureWordFinSwaps_canonical_reverse] at hq
  have he := pitmanCanonicalAction_endpoint_reverse n T f hzero j
  rw [futureWordDAction_reverse T _ _ f hzero j T le_rfl]
  simp only [futureWordReverse, ContinuousMap.coe_mk, tsub_self]
  rw [hq.1]
  simp only [futureWordPermute, Equiv.refl_symm, Equiv.refl_apply,
    List.reverse_reverse, Equiv.trans_refl]
  have hzero' := hq.2 j
  simp only [List.reverse_reverse, Equiv.trans_refl] at hzero'
  rw [hzero', sub_zero]
  exact he

/-- BBO (5.4): sum the terminal shifts of the successive finite future
operations, in the canonical transported-root order. -/
noncomputable def futureWordTerminalOffset {n : ℕ} (T : ℝ≥0)
    (σ : Equiv.Perm (Fin n)) : List ℕ → (Fin n → NonnegativePath) → Fin n → ℝ
  | [], _, _ => 0
  | i :: w, f, j => if h : i + 1 < n then
      let p := σ ⟨i, by omega⟩
      let q := σ ⟨i + 1, h⟩
      let g := futureWordDAction T ((futureWordFinSwap n i).trans σ) w f
      futureWordTerminalOffset T ((futureWordFinSwap n i).trans σ) w f j +
        (-runningGapMinimum (g p) (g q) T) * futureWordRoot p q j
    else futureWordTerminalOffset T σ w f j

/-- BBO (5.4): the terminal displacement of the finite word is the sum of
its successive root shifts. -/
theorem futureWordDAction_terminal_offset {n : ℕ} (T : ℝ≥0)
    (σ : Equiv.Perm (Fin n)) (w : List ℕ) (f : Fin n → NonnegativePath)
    (hzero : ∀ j, f j 0 = 0) (j : Fin n) :
    futureWordDAction T σ w f j T = f j T + futureWordTerminalOffset T σ w f j := by
  -- Telescope the terminal shift of each outer operation.
  induction w generalizing σ with
  | nil => simp [futureWordDAction, futureWordTerminalOffset]
  | cons i w ih =>
    by_cases hi : i + 1 < n
    · simp only [futureWordDAction, futureWordTerminalOffset, dite_eq_left hi]
      rw [(futureWordD_terminal T _ _ _ (futureWordDAction_zero T _ w f hzero)).1 j,
        ih]
      ring
    · simpa only [futureWordDAction, futureWordTerminalOffset, dite_eq_right hi] using ih σ

/-- BBO §5.3, equations (5.3)–(5.4): the canonical endpoint is the original
terminal path plus the sum of the successive finite future root shifts. -/
theorem pitmanCanonicalAction_future_terminal_offset (n : ℕ) (T : ℝ≥0)
    (f : Fin (n + 1) → NonnegativePath) (hzero : ∀ j, f j 0 = 0)
    (j : Fin (n + 1)) :
    pitmanCanonicalAction f j T = f j T +
      futureWordTerminalOffset T (Equiv.refl _) (pitmanCanonicalWord (n + 1)).reverse f j := by
  -- Combine the canonical endpoint reversal with the telescoping root shifts.
  rw [← futureWordDAction_canonical_endpoint n T f hzero j]
  exact futureWordDAction_terminal_offset T _ _ f hzero j

/-- BBO (5.3)–(5.4): every canonical transported root is positive, and its
successive terminal-shift coefficient is nonnegative. -/
theorem futureWord_canonical_root_shift_nonnegative (n : ℕ) (T : ℝ≥0)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0)
    (u v : List ℕ) (i : ℕ)
    (hword : (pitmanCanonicalWord n).reverse = u ++ i :: v) :
    ∃ hi : i + 1 < n,
      let σ := futureWordFinSwaps n u
      let p : Fin n := σ ⟨i, by omega⟩
      let q : Fin n := σ ⟨i + 1, hi⟩
      let g := futureWordDAction T ((futureWordFinSwap n i).trans σ) v f
      p < q ∧ 0 ≤ -runningGapMinimum (g p) (g q) T := by
  -- Canonical root ordering comes from the checked swap enumeration.
  obtain ⟨hi, hpositive⟩ := futureWordFinSwaps_canonical_positive n u v i hword
  refine ⟨hi, hpositive, ?_⟩
  -- The input to this D operation starts at zero, so its shift is nonnegative.
  exact (futureWordD_terminal T _ _ _ (futureWordDAction_zero T _ v f hzero)).2

end PathLaws.DL

end
