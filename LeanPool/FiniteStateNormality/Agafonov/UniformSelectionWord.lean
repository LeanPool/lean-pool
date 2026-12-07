/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.RecurrentComponent

/-!
# Uniform Selection Word
-/

@[expose] public section

namespace Agafonov.Selector
variable {α : Type u} {Q : Type v}

/-- Reach an accepting pre-read state, then consume a letter to force one output. -/
theorem exists_selecting_word_of_reaches (M : Selector α Q) {p t : Q}
    (hpt : M.Reaches p t) (ht : M.keep t = true) (a : α) :
    ∃ u : List α, 0 < (M.select p u).length := by
  obtain ⟨u, hu⟩ := hpt
  refine ⟨u ++ [a], ?_⟩
  rw [select_append, hu]
  simp [select, ht]

/-- Individual reachability of selection gives one selecting word for a finite list. -/
theorem exists_uniform_selecting_word_of_list (M : Selector α Q) (root : Q)
    (hreach : ∀ p, M.Reaches root p → ∃ u : List α, 0 < (M.select p u).length)
    (states : List Q) :
    ∃ u : List α, ∀ p ∈ states, M.Reaches root p → 0 < (M.select p u).length := by
  classical
  induction states with
  | nil => exact ⟨[], by simp⟩
  | cons p states ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases hp : M.Reaches root p
    · obtain ⟨v, hv⟩ := hreach (M.run p u) (hp.trans ⟨u, rfl⟩)
      refine ⟨u ++ v, ?_⟩
      intro r hr hroot
      simp only [List.mem_cons] at hr
      rw [select_append, List.length_append]
      rcases hr with rfl | hr
      · omega
      · have h := hu r hr hroot
        omega
    · refine ⟨u, ?_⟩
      intro r hr hroot
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact False.elim (hp hroot)
      · exact hu r hr hroot

/-- A closed component with an accepting state admits a uniform nonempty selecting word. -/
theorem exists_uniform_selecting_word {q : Nat} (M : Selector α (Fin q))
    {root t : Fin q} (hroot : M.ClosedState root) (ht : M.Reaches root t)
    (hkeep : M.keep t = true) (a : α) :
    ∃ u : List α, 0 < u.length ∧
      ∀ p, M.Reaches root p → 0 < (M.select p u).length := by
  have hreach : ∀ p, M.Reaches root p → ∃ u : List α, 0 < (M.select p u).length := by
    intro p hp
    exact M.exists_selecting_word_of_reaches ((hroot p hp).trans ht) hkeep a
  obtain ⟨u, hu⟩ := M.exists_uniform_selecting_word_of_list root hreach
    (List.ofFn (fun i : Fin q => i))
  have hforall : ∀ p, M.Reaches root p → 0 < (M.select p u).length :=
    fun p hp => hu p (List.mem_ofFn.mpr ⟨p, rfl⟩) hp
  exact ⟨u, Nat.lt_of_lt_of_le (hforall root (Reaches.refl M root))
    (M.select_length_le root u), hforall⟩

/-- Every finite prefix of an infinite-output run has a continuation producing output. -/
theorem InfiniteOutput.selecting_continuation {M : Selector α Q} {x : Nat → α}
    (h : M.InfiniteOutput x) (N : Nat) :
    ∃ n, 0 < (M.select (M.run M.start (prefixList x N))
      (prefixList (fun i => x (N + i)) n)).length := by
  obtain ⟨m, hm⟩ := h ((M.select M.start (prefixList x N)).length + 1)
  have hNm : N ≤ m := by
    by_cases hNm : N ≤ m
    · exact hNm
    · have hmN : m ≤ N := by omega
      have hlen := M.select_prefix_length_mono M.start x hmN
      omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hNm
  refine ⟨n, ?_⟩
  rw [prefix_add, select_append, List.length_append] at hm
  omega

/-- A positive finite output witnesses a reachable accepting state. -/
theorem exists_reaches_keep_of_select_pos (M : Selector α Q) (p : Q) (u : List α)
    (h : 0 < (M.select p u).length) :
    ∃ t, M.Reaches p t ∧ M.keep t = true := by
  induction u generalizing p with
  | nil => simp [select] at h
  | cons a u ih =>
    cases hp : M.keep p
    · have h' : 0 < (M.select (M.step p a) u).length := by simpa [select, hp] using h
      obtain ⟨t, hpt, ht⟩ := ih (M.step p a) h'
      exact ⟨t, (show M.Reaches p (M.step p a) from ⟨[a], rfl⟩).trans hpt, ht⟩
    · exact ⟨p, Reaches.refl M p, hp⟩

/-- The eventual component has a word forcing selection from every reachable state. -/
theorem normal_infinite_reachable_selecting_word {b q : Nat}
    (M : Selector (Fin b) (Fin q)) {x : Nat → Fin b}
    (hx : IsNormal x) (hI : M.InfiniteOutput x) :
    ∃ (N : Nat) (u : List (Fin b)), 0 < u.length ∧
      ∀ p, M.Reaches (M.run M.start (prefixList x N)) p → 0 < (M.select p u).length := by
  obtain ⟨N, hN⟩ := M.normal_reaches_closedState hx
  obtain ⟨d, hd⟩ := hI.selecting_continuation N
  obtain ⟨t, hreach, hkeep⟩ := M.exists_reaches_keep_of_select_pos
    (M.run M.start (prefixList x N)) (prefixList (fun i => x (N + i)) d) hd
  obtain ⟨u, hu, hforce⟩ := M.exists_uniform_selecting_word hN hreach hkeep (x 0)
  exact ⟨N, u, hu, hforce⟩

/-- The forcing-word input needed for a positive-density proof.
No positive-density assumption is used: only normality and infinite output. -/
theorem normal_infinite_uniform_selecting_word {b q : Nat}
    (M : Selector (Fin b) (Fin q)) {x : Nat → Fin b}
    (hx : IsNormal x) (hI : M.InfiniteOutput x) :
    ∃ (N : Nat) (u : List (Fin b)), 0 < u.length ∧
      ∀ n, N ≤ n → 0 < (M.select (M.run M.start (prefixList x n)) u).length := by
  obtain ⟨N, hN⟩ := M.normal_reaches_closedState hx
  obtain ⟨d, hd⟩ := hI.selecting_continuation N
  obtain ⟨t, hreach, hkeep⟩ := M.exists_reaches_keep_of_select_pos
    (M.run M.start (prefixList x N)) (prefixList (fun i => x (N + i)) d) hd
  obtain ⟨u, hu, hforce⟩ := M.exists_uniform_selecting_word hN hreach hkeep (x 0)
  refine ⟨N, u, hu, ?_⟩
  intro n hn
  apply hforce
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨prefixList (fun i => x (N + i)) e, ?_⟩
  rw [prefix_add, run_append]

end Agafonov.Selector
