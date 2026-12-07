/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Normality

/-!
# Recurrent Component
-/

@[expose] public section

namespace Agafonov.Selector
variable {α : Type u} {Q : Type v}

/-- Reachability by a finite input word. -/
def Reaches (M : Selector α Q) (p q : Q) : Prop := ∃ u : List α, M.run p u = q

namespace Reaches
variable {M : Selector α Q} {p q r : Q}

theorem refl (M : Selector α Q) (p : Q) : M.Reaches p p := ⟨[], rfl⟩

theorem trans (h : M.Reaches p q) (h' : M.Reaches q r) : M.Reaches p r := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  exact ⟨u ++ v, by rw [run_append, hu, hv]⟩

end Reaches

/-- A state in a closed strongly connected component: every reachable state can return. -/
def ClosedState (M : Selector α Q) (p : Q) : Prop :=
  ∀ q, M.Reaches p q → M.Reaches q p

theorem ClosedState.of_reaches {M : Selector α Q} {p q : Q}
    (hp : M.ClosedState p) (hpq : M.Reaches p q) : M.ClosedState q := by
  intro r hqr
  exact (hp r (hpq.trans hqr)).trans hpq

theorem ClosedState.run {M : Selector α Q} {p : Q}
    (hp : M.ClosedState p) (u : List α) : M.ClosedState (M.run p u) :=
  hp.of_reaches ⟨u, rfl⟩

/-- A finite list covering the reachable states suffices to find a closed component. -/
theorem exists_closedState_of_cover (M : Selector α Q) (states : List Q) (p : Q)
    (hcover : ∀ q, M.Reaches p q → q ∈ states) :
    ∃ q, M.Reaches p q ∧ M.ClosedState q := by
  classical
  induction states generalizing p with
  | nil =>
    have h := hcover p (Reaches.refl M p)
    simp only [List.not_mem_nil] at h
  | cons a states ih =>
    by_cases hex : ∃ q, M.Reaches p q ∧ ¬ M.Reaches q a
    · obtain ⟨q, hpq, hqa⟩ := hex
      have hcover' : ∀ r, M.Reaches q r → r ∈ states := by
        intro r hqr
        have hr := hcover r (hpq.trans hqr)
        simp only [List.mem_cons] at hr
        rcases hr with hr | hr
        · subst r
          exact False.elim (hqa hqr)
        · exact hr
      obtain ⟨r, hqr, hr⟩ := ih q hcover'
      exact ⟨r, hpq.trans hqr, hr⟩
    · have hreturn : ∀ q, M.Reaches p q → M.Reaches q a := by
        intro q hpq
        apply Classical.byContradiction
        intro hqa
        exact hex ⟨q, hpq, hqa⟩
      have hpa := hreturn p (Reaches.refl M p)
      refine ⟨a, hpa, ?_⟩
      intro r har
      exact hreturn r (hpa.trans har)

/-- Every state of a finite machine can reach a closed component. -/
theorem exists_closedState {q : Nat} (M : Selector α (Fin q)) (p : Fin q) :
    ∃ r, M.Reaches p r ∧ M.ClosedState r := by
  apply M.exists_closedState_of_cover (List.ofFn (fun i : Fin q => i)) p
  intro r _
  exact List.mem_ofFn.mpr ⟨r, rfl⟩

/-- One word sends each state in a chosen finite list into a closed component. -/
theorem exists_closed_word_of_list (M : Selector α Q)
    (hreach : ∀ p, ∃ q, M.Reaches p q ∧ M.ClosedState q) (states : List Q) :
    ∃ u : List α, ∀ p ∈ states, M.ClosedState (M.run p u) := by
  induction states with
  | nil => exact ⟨[], by simp⟩
  | cons p states ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨q, ⟨v, hv⟩, hq⟩ := hreach (M.run p u)
    refine ⟨u ++ v, ?_⟩
    intro r hr
    simp only [List.mem_cons] at hr
    rw [run_append]
    rcases hr with rfl | hr
    · rw [hv]
      exact hq
    · exact (hu r hr).run v

/-- Schnorr–Stimm Lemma 2.6: one word simultaneously enters closed components. -/
theorem exists_closed_word {q : Nat} (M : Selector α (Fin q)) :
    ∃ u : List α, ∀ p, M.ClosedState (M.run p u) := by
  obtain ⟨u, hu⟩ := M.exists_closed_word_of_list (M.exists_closedState)
    (List.ofFn (fun i : Fin q => i))
  exact ⟨u, fun p => hu p (List.mem_ofFn.mpr ⟨p, rfl⟩)⟩

/-- Every normal input drives a finite machine into a closed component.
This is a pointwise statement about each normal stream, not an almost-everywhere result. -/
theorem normal_reaches_closedState {b q : Nat} (M : Selector (Fin b) (Fin q))
    {x : Nat → Fin b} (hx : IsNormal x) :
    ∃ n, M.ClosedState (M.run M.start (prefixList x n)) := by
  obtain ⟨u, hu⟩ := M.exists_closed_word
  obtain ⟨i, hi⟩ := hx.block_occurs u
  refine ⟨i + u.length, ?_⟩
  rw [prefix_add, hi, run_append]
  exact hu _

/-- Once the run enters a closed component, every later prefix remains in one. -/
theorem ClosedState.later_prefix {M : Selector α Q} {x : Nat → α} {n m : Nat}
    (hn : M.ClosedState (M.run M.start (prefixList x n))) (hm : n ≤ m) :
    M.ClosedState (M.run M.start (prefixList x m)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [prefix_add, run_append]
  exact hn.run _

/-- The recurrent-component reduction holds for all sufficiently long prefixes. -/
theorem normal_eventually_closedState {b q : Nat} (M : Selector (Fin b) (Fin q))
    {x : Nat → Fin b} (hx : IsNormal x) :
    ∃ N, ∀ n, N ≤ n → M.ClosedState (M.run M.start (prefixList x n)) := by
  obtain ⟨N, hN⟩ := M.normal_reaches_closedState hx
  exact ⟨N, fun _ hn => hN.later_prefix hn⟩

end Agafonov.Selector
