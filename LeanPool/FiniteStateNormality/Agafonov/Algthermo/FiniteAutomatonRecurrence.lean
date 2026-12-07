/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Agafonov/Algthermo/FiniteAutomatonRecurrence.lean
module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AdaptiveRecurrence
public import LeanPool.FiniteStateNormality.Agafonov.Normality
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Recurrence of finite automata on normal streams

A common forcing word can be constructed from the finite set of
states actually visited by an automaton. Normality gives a positive
linear count of its occurrences, and each occurrence forces a visit
to a cofinally visited state within a uniformly bounded interval.
-/

@[expose] public section



namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

/-- Processing a finite word from a supplied automaton state. -/
def finiteWordRun {b : ℕ} {Q : Type*}
    (next : Q → Fin b → Q) (s : Q) (w : List (Fin b)) : Q :=
  w.foldl next s

/-- Automaton state before reading the letter at time n. -/
def finiteLetterRun {b : ℕ} {Q : Type*}
    (next : Q → Fin b → Q) (s : Q) (x : ℕ → Fin b) (n : ℕ) : Q :=
  finiteWordRun next s (prefixList x n)

theorem finiteWordRun_append {b : ℕ} {Q : Type*}
    (next : Q → Fin b → Q) (s : Q) (u v : List (Fin b)) :
    finiteWordRun next s (u ++ v) =
      finiteWordRun next (finiteWordRun next s u) v := by
  simp only [finiteWordRun, List.foldl_append]

theorem finiteLetterRun_succ {b : ℕ} {Q : Type*}
    (next : Q → Fin b → Q) (s : Q) (x : ℕ → Fin b) (n : ℕ) :
    finiteLetterRun next s x (n + 1) =
      next (finiteLetterRun next s x n) (x n) := by
  simp only [finiteLetterRun, finiteWordRun,
    AdaptiveMultiheadGambler.prefixList_snoc',
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem finiteLetterRun_add {b : ℕ} {Q : Type*}
    (next : Q → Fin b → Q) (s : Q) (x : ℕ → Fin b) (n m : ℕ) :
    finiteLetterRun next s x (n + m) =
      finiteWordRun next (finiteLetterRun next s x n)
        (prefixList (fun j => x (n + j)) m) := by
  change finiteWordRun next s (prefixList x (n + m)) =
    finiteWordRun next (finiteWordRun next s (prefixList x n))
      (prefixList (fun j => x (n + j)) m)
  rw [prefix_add, finiteWordRun_append]

/-- A word covers a starting state when an initial segment reaches the
target or leaves a specified set of states. -/
private def wordCovers {b : ℕ} {Q : Type*}
    (next : Q → Fin b → Q) (E : Q → Prop) (target s : Q)
    (w : List (Fin b)) : Prop :=
  ∃ j, j ≤ w.length ∧
    (finiteWordRun next s (w.take j) = target ∨
      ¬ E (finiteWordRun next s (w.take j)))

private theorem wordCovers_append {b : ℕ} {Q : Type*}
    (next : Q → Fin b → Q) (E : Q → Prop) (target s : Q)
    (u v : List (Fin b)) (hu : wordCovers next E target s u) :
    wordCovers next E target s (u ++ v) := by
  obtain ⟨j, hj, h⟩ := hu
  refine ⟨j, by simp only [List.length_append]; omega, ?_⟩
  simpa only [List.take_append_of_le_length hj] using h

/-- A single word forces every start to the target or outside E, assuming
all members of E can reach the target by some word. -/
private theorem exists_common_word {b : ℕ} {Q : Type*}
    [Finite Q]
    (next : Q → Fin b → Q) (E : Q → Prop) (target : Q)
    (hreach : ∀ s, E s → ∃ w, finiteWordRun next s w = target) :
    ∃ w : List (Fin b), ∀ s, wordCovers next E target s w := by
  classical
  let := Fintype.ofFinite Q
  have hbuild : ∀ t : Finset Q,
      ∃ w : List (Fin b), ∀ s ∈ t, wordCovers next E target s w := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨[], by simp⟩
    | @insert s t _hs ih =>
        obtain ⟨w, hw⟩ := ih
        by_cases hcovered : wordCovers next E target s w
        · refine ⟨w, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzt
          · exact hcovered
          · exact hw z hzt
        · have hinside : E (finiteWordRun next s w) := by
            by_cases he : E (finiteWordRun next s w)
            · exact he
            · exfalso
              apply hcovered
              refine ⟨w.length, le_rfl, Or.inr ?_⟩
              simpa using he
          obtain ⟨v, hv⟩ := hreach (finiteWordRun next s w) hinside
          have hnew : wordCovers next E target s (w ++ v) := by
            refine ⟨(w ++ v).length, le_rfl, Or.inl ?_⟩
            simpa only [List.take_length, finiteWordRun_append] using hv
          refine ⟨w ++ v, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzt
          · exact hnew
          · exact wordCovers_append next E target z w v (hw z hzt)
  obtain ⟨w, hw⟩ := hbuild Finset.univ
  exact ⟨w, fun s => hw s (Finset.mem_univ s)⟩

/-- From any actually visited state there is a word leading to any
state that is visited cofinally on the same run. -/
private theorem visited_reaches_recurrent {b : ℕ} {Q : Type*}
    (next : Q → Fin b → Q) (start : Q) (x : ℕ → Fin b)
    (target s : Q)
    (hvisited : ∃ n, finiteLetterRun next start x n = s)
    (hrecurrent : ∀ N, ∃ n ≥ N,
      finiteLetterRun next start x n = target) :
    ∃ w, finiteWordRun next s w = target := by
  obtain ⟨n, hn⟩ := hvisited
  obtain ⟨m, hnm, hm⟩ := hrecurrent n
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine ⟨prefixList (fun j => x (n + j)) d, ?_⟩
  have h := finiteLetterRun_add next start x n d
  rw [hn, hm] at h
  exact h.symm

/-- Every occurrence of the common word forces a visit to the recurrent
target, because actual states are all in the set of visited states. -/
private theorem common_word_forces_visit {b : ℕ} {Q : Type*}
    (next : Q → Fin b → Q) (start : Q) (x : ℕ → Fin b)
    (target : Q) (w : List (Fin b))
    (hw : ∀ s,
      wordCovers next
        (fun t => ∃ n, finiteLetterRun next start x n = t)
        target s w)
    (i : ℕ)
    (hi : prefixList (fun j => x (i + j)) w.length = w) :
    ∃ j, j ≤ w.length ∧ finiteLetterRun next start x (i + j) = target := by
  obtain ⟨j, hj, hcover⟩ := hw (finiteLetterRun next start x i)
  have hlen : w.length = j + (w.length - j) := by omega
  have hsplit :
      prefixList (fun t => x (i + t)) w.length =
        prefixList (fun t => x (i + t)) j ++
          prefixList (fun t => x (i + (j + t))) (w.length - j) := by
    calc
      _ = prefixList (fun t => x (i + t)) (j + (w.length - j)) :=
        congrArg (prefixList (fun t => x (i + t))) hlen
      _ = _ := prefix_add (fun t => x (i + t)) j (w.length - j)
  have htake :
      (prefixList (fun t => x (i + t)) w.length).take j =
        prefixList (fun t => x (i + t)) j := by
    rw [hsplit]
    rw [List.take_append_of_le_length (by simp)]
    simp
  have hsegment : prefixList (fun t => x (i + t)) j = w.take j := by
    calc
      _ = (prefixList (fun t => x (i + t)) w.length).take j :=
        htake.symm
      _ = w.take j := by rw [hi]
  have hrun :
      finiteLetterRun next start x (i + j) =
        finiteWordRun next (finiteLetterRun next start x i) (w.take j) := by
    rw [finiteLetterRun_add, hsegment]
  refine ⟨j, hj, ?_⟩
  rcases hcover with heq | hnot
  · rw [hrun]
    exact heq
  · have hvisited :
        ∃ n, finiteLetterRun next start x n =
          finiteWordRun next (finiteLetterRun next start x i) (w.take j) := by
      refine ⟨i + j, ?_⟩
      exact hrun
    exact False.elim (hnot hvisited)

/-- Numeric indicator of an occurrence beginning at a given index. -/
private def wordIndicator {b : ℕ}
    (x : ℕ → Fin b) (w : List (Fin b)) (i : ℕ) : ℕ :=
  if prefixList (fun j => x (i + j)) w.length == w then 1 else 0

private theorem blockCount_eq_indicator_sum {b : ℕ}
    (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) :
    blockCount x w n = ∑ i ∈ Finset.range n, wordIndicator x w i := by
  induction n with
  | zero =>
      simp [blockCount, wordIndicator]
  | succ n ih =>
      simp only [blockCount, List.range_succ, List.countP_append,
        List.countP_singleton, Finset.sum_range_succ, wordIndicator] at *
      rw [ih]

private theorem sum_shift_le (F : ℕ → ℕ) (n L j : ℕ) (hj : j ≤ L) :
    (∑ i ∈ Finset.range n, F (i + j)) ≤
      ∑ i ∈ Finset.range (n + L), F i := by
  have h₁ : (∑ i ∈ Finset.range n, F (j + i)) ≤
      ∑ i ∈ Finset.range (j + n), F i := by
    rw [Finset.sum_range_add]
    omega
  have h₂ : (∑ i ∈ Finset.range (j + n), F i) ≤
      ∑ i ∈ Finset.range (n + L), F i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  simpa only [Nat.add_comm] using le_trans h₁ h₂

private theorem sum_sliding_le (F : ℕ → ℕ) (n L : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range L, F (i + j)) ≤
      L * ∑ i ∈ Finset.range (n + L), F i := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range (n + L), F i := by
      apply Finset.sum_le_sum
      intro j hj
      exact sum_shift_le F n L j (le_of_lt (Finset.mem_range.mp hj))
    _ = _ := by simp

private theorem visits_eq_indicator_sum {b : ℕ} {Q : Type*}
    [DecidableEq Q] (next : Q → Fin b → Q) (start target : Q)
    (x : ℕ → Fin b) (n : ℕ) :
    ((Finset.range n).filter
      (fun t => finiteLetterRun next start x t = target)).card =
      ∑ t ∈ Finset.range n,
        (if finiteLetterRun next start x t = target then 1 else 0) := by
  classical
  calc
    _ = ∑ t ∈ (Finset.range n).filter
        (fun t => finiteLetterRun next start x t = target), (1 : ℕ) := by simp
    _ = _ := by rw [Finset.sum_filter]

/-- Sliding occurrences are charged to visits in a bounded window.
The right endpoint is included, so the factor is word length plus one. -/
private theorem blockCount_le_visits {b : ℕ} {Q : Type*}
    [DecidableEq Q] (next : Q → Fin b → Q) (start target : Q)
    (x : ℕ → Fin b) (w : List (Fin b)) (M N : ℕ)
    (hforce : ∀ i, prefixList (fun j => x (i + j)) w.length = w →
      ∃ j, j ≤ w.length ∧ finiteLetterRun next start x (i + j) = target)
    (hMN : M + (w.length + 1) ≤ N) :
    blockCount x w M ≤ (w.length + 1) *
      ((Finset.range N).filter
        (fun t => finiteLetterRun next start x t = target)).card := by
  rw [blockCount_eq_indicator_sum]
  calc
    (∑ i ∈ Finset.range M, wordIndicator x w i) ≤
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (w.length + 1),
          (if finiteLetterRun next start x (i + j) = target then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i _hi
      by_cases hhit : (prefixList (fun j => x (i + j)) w.length == w) = true
      · have heq : prefixList (fun j => x (i + j)) w.length = w :=
          beq_iff_eq.mp hhit
        obtain ⟨j, hj, hv⟩ := hforce i heq
        have hjmem : j ∈ Finset.range (w.length + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        have hsingleBound :
            (if finiteLetterRun next start x (i + j) = target then (1 : ℕ) else 0) ≤
              ∑ j' ∈ Finset.range (w.length + 1),
                (if finiteLetterRun next start x (i + j') = target
                  then (1 : ℕ) else 0) := by
          exact Finset.single_le_sum
            (fun j' _ => Nat.zero_le
              (if finiteLetterRun next start x (i + j') = target
                then (1 : ℕ) else 0)) hjmem
        have hsingle : 1 ≤ ∑ j' ∈ Finset.range (w.length + 1),
            (if finiteLetterRun next start x (i + j') = target then 1 else 0) := by
          calc
            1 = (if finiteLetterRun next start x (i + j) = target then 1 else 0) := by
              simp [hv]
            _ ≤ _ := hsingleBound
        simpa [wordIndicator, hhit] using hsingle
      · simp [wordIndicator, hhit]
    _ ≤ (w.length + 1) * ∑ t ∈ Finset.range (M + (w.length + 1)),
          (if finiteLetterRun next start x t = target then 1 else 0) :=
      sum_sliding_le
        (fun t => if finiteLetterRun next start x t = target then 1 else 0)
        M (w.length + 1)
    _ ≤ (w.length + 1) * ∑ t ∈ Finset.range N,
          (if finiteLetterRun next start x t = target then 1 else 0) := by
      exact Nat.mul_le_mul_left _
        (Finset.sum_le_sum_of_subset (Finset.range_mono hMN))
    _ = _ := by
      rw [visits_eq_indicator_sum]

/-- Every state visited arbitrarily late by a finite automaton on a normal
stream has positive lower physical-time density. -/
theorem finiteLetterRun_recurrence {b : ℕ} {Q : Type*}
    [Finite Q] (hb : 2 ≤ b)
    (next : Q → Fin b → Q) (start : Q)
    (x : ℕ → Fin b) (target : Q) (hx : IsNormal x)
    (hrecurrent : ∀ N, ∃ n ≥ N,
      finiteLetterRun next start x n = target) :
    PositiveDensity (fun n => finiteLetterRun next start x n = target) := by
  classical
  let := Fintype.ofFinite Q
  let E : Q → Prop := fun t => ∃ n, finiteLetterRun next start x n = t
  have hreach : ∀ t, E t → ∃ v, finiteWordRun next t v = target := by
    intro t ht
    exact visited_reaches_recurrent next start x target t ht hrecurrent
  obtain ⟨w, hw⟩ := exists_common_word next E target hreach
  have hforce : ∀ i, prefixList (fun j => x (i + j)) w.length = w →
      ∃ j, j ≤ w.length ∧ finiteLetterRun next start x (i + j) = target := by
    intro i hi
    exact common_word_forces_visit next start x target w hw i hi
  obtain ⟨N₀, hN₀⟩ := hx w 2 (by decide)
  let L : ℕ := w.length + 1
  have hL : 0 < L := by dsimp [L]; omega
  let D : ℕ := 4 * b ^ w.length * L
  have hD : 0 < D := by
    dsimp [D]
    exact Nat.mul_pos
      (Nat.mul_pos (by decide) (pow_pos (by omega : 0 < b) _)) hL
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  let N : ℕ := max (N₀ + L) (2 * L)
  refine ⟨(D : ℝ)⁻¹, inv_pos.mpr hDreal, ?_⟩
  apply Filter.eventually_atTop.2
  refine ⟨N, ?_⟩
  intro n hn
  have hN₀L : N₀ + L ≤ n := le_trans (le_max_left _ _) hn
  have h2L : 2 * L ≤ n := le_trans (le_max_right _ _) hn
  have hM₀ : N₀ ≤ n - L := by omega
  have hMN : n - L + (w.length + 1) ≤ n := by dsimp [L] at *; omega
  have hsmall : n ≤ 2 * (n - L) := by omega
  have hnormal := hN₀ (n - L) hM₀
  have hcountLower :
      n - L ≤ 2 * (b ^ w.length * blockCount x w (n - L)) := by
    omega
  have hcountUpper :=
    blockCount_le_visits next start target x w (n - L) n hforce hMN
  let C : ℕ := ((Finset.range n).filter
    (fun t => finiteLetterRun next start x t = target)).card
  have hcountMul :
      b ^ w.length * blockCount x w (n - L) ≤
        b ^ w.length * ((w.length + 1) * C) := by
    exact Nat.mul_le_mul_left _ hcountUpper
  have hmiddle :
      n - L ≤ 2 * (b ^ w.length * ((w.length + 1) * C)) :=
    le_trans hcountLower (Nat.mul_le_mul_left 2 hcountMul)
  have hnat : n ≤ D * C := by
    calc
      n ≤ 2 * (n - L) := hsmall
      _ ≤ 2 * (2 * (b ^ w.length * ((w.length + 1) * C))) :=
        Nat.mul_le_mul_left 2 hmiddle
      _ = D * C := by dsimp [D, L]; ring
  have hreal : (n : ℝ) ≤ (D : ℝ) * (C : ℝ) := by
    exact_mod_cast hnat
  have hdiv : (n : ℝ) / (D : ℝ) ≤ (C : ℝ) :=
    (div_le_iff₀ hDreal).2 (hreal.trans_eq (mul_comm _ _))
  have hnpositive : (0 : ℝ) < (n : ℝ) := by
    have hnp : 0 < n := by omega
    exact_mod_cast hnp
  have hfreq :
      frequency (fun t => finiteLetterRun next start x t = target) n =
        (C : ℝ) / (n : ℝ) := by
    classical
    unfold frequency
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (n : ℝ))
    ext t
    simp only [Finset.mem_filter]
  rw [hfreq]
  apply (le_div_iff₀ hnpositive).2
  calc
    (D : ℝ)⁻¹ * (n : ℝ) = (n : ℝ) / (D : ℝ) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ (C : ℝ) := hdiv

end Agafonov.Algthermo
