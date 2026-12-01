/-
Copyright (c) 2026 Srihari Maruthachalam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Srihari Maruthachalam
-/

/-
Adapted for Lean Pool from harimaruthachalam/dtw-lean at a2b27a4d28965858c655494963467ed94922ec1a.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

/- The upstream MIT license notice is reproduced in LeanPool/DynamicTimeWarping.lean. -/

module

public import LeanPool.DynamicTimeWarping.Path
public import LeanPool.DynamicTimeWarping.Recurrence

/-!
# Relation to the textbook path conditions, and path length

Keogh & Ratanamahatana (KAIS 2005, p. 5) state three conditions on a warping path
`W = w₁, …, w_K`:
* boundary: `w₁ = (1,1)` and `w_K = (m,n)`;
* continuity: if `w_k = (a,b)` and `w_{k-1} = (a',b')` then `a - a' ≤ 1` and `b - b' ≤ 1`;
* monotonicity: `a - a' ≥ 0` and `b - b' ≥ 0`.

They also state `max(m, n) ≤ K < m + n - 1` for sequence lengths `m, n` (1-indexed).

* `DTW.step_iff`: our `Step r q` is exactly continuity ∧ monotonicity ∧ `r ≠ q`. The textbook
  conditions additionally allow a repeated cell. Repeating a cell never lowers the cost of a
  nonnegative cost function, so the minima agree.
* `DTW.IsWarpingPath.length_le`, `DTW.IsWarpingPath.le_length`: in our 0-indexed convention
  (last indices `m, n`, lengths `m+1, n+1`), `max m n + 1 ≤ K ≤ m + n + 1`.
* `DTW.exists_isWarpingPath_length_eq`: the upper bound is attained for every `m, n`. In the
  1-indexed notation of KAIS 2005 this reads `K = m + n - 1`, so the upper bound there should be
  `≤` rather than `<`.
-/

@[expose] public section

namespace DTW

/-- `Step` is continuity + monotonicity + strict progress. -/
theorem step_iff (r q : ℕ × ℕ) :
    Step r q ↔ (r.1 ≤ q.1 ∧ q.1 ≤ r.1 + 1) ∧ (r.2 ≤ q.2 ∧ q.2 ≤ r.2 + 1) ∧ r ≠ q := by
  obtain ⟨a, b⟩ := r
  obtain ⟨i, j⟩ := q
  simp only [Step, ne_eq, Prod.mk.injEq]
  omega

theorem length_bounds_aux {p : List (ℕ × ℕ)} (hhead : p.head? = some (0, 0))
    (hchain : p.IsChain Step) {e : ℕ × ℕ} (he : p.getLast? = some e) :
    max e.1 e.2 + 1 ≤ p.length ∧ p.length ≤ e.1 + e.2 + 1 := by
  induction p using List.reverseRecOn generalizing e with
  | nil => simp at he
  | append_singleton l q ih =>
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at he
    subst he
    rcases hl : l.getLast? with _ | r
    · rw [List.getLast?_eq_none_iff] at hl
      subst hl
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp
    · have hne : l ≠ [] := by rintro rfl; simp at hl
      have hstep : Step r q := (List.isChain_append.1 hchain).2.2 r hl q (by simp)
      have hhead' : l.head? = some (0, 0) := by
        obtain ⟨s, l', rfl⟩ := List.exists_cons_of_ne_nil hne
        simpa using hhead
      obtain ⟨h₁, h₂⟩ := ih hhead' hchain.left_of_append hl
      rw [List.length_append, List.length_singleton]
      have := (step_iff r q).1 hstep
      obtain ⟨⟨_, _⟩, ⟨_, _⟩, hne'⟩ := this
      have hsum : r.1 + r.2 + 1 ≤ q.1 + q.2 := by
        by_contra hcon
        exact hne' (Prod.ext (by omega) (by omega))
      constructor <;> omega

/-- A warping path to `(m,n)` has at most `m + n + 1` cells. -/
theorem IsWarpingPath.length_le {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p) :
    p.length ≤ m + n + 1 :=
  (length_bounds_aux hp.head hp.chain (e := (m, n)) hp.last).2

/-- A warping path to `(m,n)` has at least `max m n + 1` cells. -/
theorem IsWarpingPath.le_length {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p) :
    max m n + 1 ≤ p.length :=
  (length_bounds_aux hp.head hp.chain (e := (m, n)) hp.last).1

/-- The upper bound is attained: for all `m, n` there is a warping path with `m + n + 1`
cells (first along the column `i = 0`, then along the row `j = n`). -/
theorem exists_isWarpingPath_length_eq (m n : ℕ) :
    ∃ p, IsWarpingPath m n p ∧ p.length = m + n + 1 := by
  induction m with
  | zero =>
    induction n with
    | zero => exact ⟨[(0, 0)], isWarpingPath_singleton, rfl⟩
    | succ n ih =>
      obtain ⟨p, hp, hl⟩ := ih
      exact ⟨p ++ [(0, n + 1)], hp.snoc (q := (0, n + 1)) (by simp [Step]), by simp [hl]⟩
  | succ m ih =>
    obtain ⟨p, hp, hl⟩ := ih
    exact ⟨p ++ [(m + 1, n)], hp.snoc (q := (m + 1, n)) (by simp [Step]), by simp [hl]; omega⟩

/-- The lower bound is attained too: the "diagonal first" path has `max m n + 1` cells. -/
theorem exists_isWarpingPath_length_eq_max (m n : ℕ) :
    ∃ p, IsWarpingPath m n p ∧ p.length = max m n + 1 := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => exact ⟨[(0, 0)], isWarpingPath_singleton, rfl⟩
    | succ n ih =>
      obtain ⟨p, hp, hl⟩ := ih
      exact ⟨p ++ [(0, n + 1)], hp.snoc (q := (0, n + 1)) (by simp [Step]), by simp [hl]⟩
  | succ m ih =>
    cases n with
    | zero =>
      obtain ⟨p, hp, hl⟩ := ih 0
      exact ⟨p ++ [(m + 1, 0)], hp.snoc (q := (m + 1, 0)) (by simp [Step]), by simp [hl]⟩
    | succ n =>
      obtain ⟨p, hp, hl⟩ := ih n
      exact ⟨p ++ [(m + 1, n + 1)], hp.snoc (q := (m + 1, n + 1)) (by simp [Step]),
        by simp [hl]⟩

end DTW

end
