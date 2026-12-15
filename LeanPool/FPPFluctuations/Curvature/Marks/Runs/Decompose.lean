/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

/-! Maximal groups of visits whose intervening vertex occurrences stay in the same tube. -/

@[expose] public section

namespace FPPCurvature

variable {ι : Type*} {N : ℕ} {visit : ℕ → ι → Prop} {inside : ι → ℕ → Prop}

/-- A run includes both boundary darts and all vertex occurrences between them. -/
structure ChannelRun (N : ℕ) (visit : ℕ → ι → Prop) (inside : ι → ℕ → Prop) where
  /-- First subdivision index of the run. -/
  first : ℕ
  /-- Last subdivision index of the run. -/
  last : ℕ
  /-- Index of the curve followed during the run. -/
  curve : ι
  ordered : first ≤ last
  beforeEnd : last < N
  firstVisit : visit first curve
  lastVisit : visit last curve
  stays : ∀ i, first ≤ i → i ≤ last + 1 → inside curve i

/-- Runs after a fixed run, together with the unchanged gaps and the condition at each break. -/
inductive ChannelRunTail (N : ℕ) (visit : ℕ → ι → Prop) (inside : ι → ℕ → Prop) :
    ChannelRun N visit inside → Type _ where
  | last (r : ChannelRun N visit inside)
      (clear : ∀ i, r.last < i → i < N → ∀ l, ¬ visit i l) :
      ChannelRunTail N visit inside r
  | next (r s : ChannelRun N visit inside)
      (order : r.last < s.first)
      (clear : ∀ i, r.last < i → i < s.first → ∀ l, ¬ visit i l)
      (breaks : r.curve = s.curve → ∃ i, r.last + 1 ≤ i ∧ i ≤ s.first ∧ ¬ inside r.curve i)
      (tail : ChannelRunTail N visit inside s) :
      ChannelRunTail N visit inside r

private theorem runs_first_maximal
    (hon : ∀ i l, visit i l → inside l i ∧ inside l (i + 1))
    {start : ℕ} (h : ∃ i, start ≤ i ∧ i < N ∧ ∃ l, visit i l) :
    ∃ r : ChannelRun N visit inside, start ≤ r.first ∧
      (∀ i, start ≤ i → i < r.first → ∀ l, ¬ visit i l) ∧
      ∀ i, r.last < i → i < N → visit i r.curve →
        ∃ j, r.last + 1 ≤ j ∧ j ≤ i ∧ ¬ inside r.curve j := by
  classical
  let a := Nat.find h
  obtain ⟨ha, haN, l, hal⟩ := Nat.find_spec h
  let test (k : ℕ) := a ≤ k ∧ visit k l ∧ ∀ x, a ≤ x → x ≤ k + 1 → inside l x
  have haTest : test a := by
    refine ⟨le_rfl, hal, fun x hax hxa => ?_⟩
    have hx : x = a ∨ x = a + 1 := by omega
    exact hx.elim (fun h => h.symm ▸ (hon a l hal).1) (fun h => h.symm ▸ (hon a l hal).2)
  let b := Nat.findGreatest test (N - 1)
  have hbound : a ≤ N - 1 := by omega
  obtain ⟨hab, hbl, hstay⟩ := Nat.findGreatest_spec hbound haTest
  have hb : b < N := by
    have := Nat.findGreatest_le (P := test) (N - 1)
    omega
  refine ⟨⟨a, b, l, hab, hb, hal, hbl, hstay⟩, ha, ?_, ?_⟩
  · intro i hsi hia m him
    exact Nat.find_min h hia ⟨hsi, Nat.lt_trans hia haN, m, him⟩
  · intro i hbi hi hil
    change b < i at hbi
    change visit i l at hil
    change ∃ j, b + 1 ≤ j ∧ j ≤ i ∧ ¬ inside l j
    by_contra! hstay'
    apply Nat.findGreatest_is_greatest (P := test) (n := N - 1) hbi (by omega)
    refine ⟨by omega, hil, fun k hak hki => ?_⟩
    by_cases hkb : k ≤ b + 1
    · exact hstay k hak hkb
    by_cases hki' : k ≤ i
    · exact hstay' k (by omega) hki'
    · have heq : k = i + 1 := by omega
      exact heq.symm ▸ (hon i l hil).2

private theorem runs_tail_exists
    (hon : ∀ i l, visit i l → inside l i ∧ inside l (i + 1))
    (r : ChannelRun N visit inside)
    (hmax : ∀ i, r.last < i → i < N → visit i r.curve →
      ∃ j, r.last + 1 ≤ j ∧ j ≤ i ∧ ¬ inside r.curve j) :
    Nonempty (ChannelRunTail N visit inside r) := by
  classical
  by_cases h : ∃ i, r.last + 1 ≤ i ∧ i < N ∧ ∃ l, visit i l
  · obtain ⟨s, hrs, hclear, hsmax⟩ := runs_first_maximal hon h
    obtain ⟨tail⟩ := runs_tail_exists hon s hsmax
    refine ⟨.next r s (by omega) (fun i hi => hclear i (by omega)) ?_ tail⟩
    intro heq
    exact hmax s.first (by omega) (Nat.lt_of_le_of_lt s.ordered s.beforeEnd) (heq.symm ▸
      s.firstVisit)
  · exact ⟨.last r (fun i hri hi l hil => h ⟨i, by omega, hi, l, hil⟩)⟩
termination_by N - r.last
decreasing_by have := s.ordered; have := s.beforeEnd; omega

/-- Starting at the first visit yields a full run decomposition. Inter-run gaps have no visits
and either switch curves or contain a vertex outside the shared tube. -/
theorem runs_decompose (hon : ∀ i l, visit i l → inside l i ∧ inside l (i + 1))
    (h : ∃ i < N, ∃ l, visit i l) :
    ∃ r : ChannelRun N visit inside,
      (∀ i < r.first, ∀ l, ¬ visit i l) ∧ Nonempty (ChannelRunTail N visit inside r) := by
  obtain ⟨i, hi, l, hil⟩ := h
  obtain ⟨r, _, hclear, hmax⟩ :=
    runs_first_maximal hon (start := 0) ⟨i, Nat.zero_le _, hi, l, hil⟩
  exact ⟨r, fun i hi' => hclear i (Nat.zero_le _) hi', runs_tail_exists hon r hmax⟩

end FPPCurvature
