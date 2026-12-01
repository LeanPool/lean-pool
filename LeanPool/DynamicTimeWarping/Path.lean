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

public import LeanPool.DynamicTimeWarping.Defs

/-!
# Structural facts about warping paths

* `DTW.IsWarpingPath.bounds`: every cell `(i,j)` of a warping path to `(m,n)` has
  `i ≤ m` and `j ≤ n`. In particular only `x 0, …, x m` and `y 0, …, y n` matter.
* `DTW.IsWarpingPath.exists_mem_row`, `DTW.IsWarpingPath.exists_mem_col`: every row
  `i ≤ m` and every column `j ≤ n` is visited. This is the property used in the lower
  bounds: every element of each sequence is matched to something.
* `DTW.IsWarpingPath.swap`: transposing a warping path gives a warping path.
* `DTW.IsWarpingPath.eq_cons`: a warping path with `(m,n) ≠ (0,0)` is `(0,0) :: rest` with
  `rest` a nonempty list ending at `(m,n)`.
-/

@[expose] public section

namespace DTW

theorem Step.fst_le {r q : ℕ × ℕ} (h : Step r q) : r.1 ≤ q.1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem Step.snd_le {r q : ℕ × ℕ} (h : Step r q) : r.2 ≤ q.2 := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem Step.fst_le_succ {r q : ℕ × ℕ} (h : Step r q) : q.1 ≤ r.1 + 1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem Step.snd_le_succ {r q : ℕ × ℕ} (h : Step r q) : q.2 ≤ r.2 + 1 := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem Step.swap {r q : ℕ × ℕ} (h : Step r q) : Step r.swap q.swap := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inr (Or.inl ⟨h₂, h₁⟩)
  · exact Or.inl ⟨h₂, h₁⟩
  · exact Or.inr (Or.inr ⟨h₂, h₁⟩)

/-- Bounds and row coverage, for a chain from `(0,0)` ending at an arbitrary cell `e`. -/
theorem bounds_and_rows_aux {p : List (ℕ × ℕ)} (hhead : p.head? = some (0, 0))
    (hchain : p.IsChain Step) {e : ℕ × ℕ} (he : p.getLast? = some e) :
    (∀ q ∈ p, q.1 ≤ e.1 ∧ q.2 ≤ e.2) ∧ ∀ i ≤ e.1, ∃ j, (i, j) ∈ p := by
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
      refine ⟨by simp, fun i hi => ⟨0, ?_⟩⟩
      simp only [Nat.le_zero] at hi
      simp [hi]
    · have hne : l ≠ [] := by rintro rfl; simp at hl
      have hstep : Step r q := (List.isChain_append.1 hchain).2.2 r hl q (by simp)
      have hhead' : l.head? = some (0, 0) := by
        obtain ⟨s, l', rfl⟩ := List.exists_cons_of_ne_nil hne
        simpa using hhead
      obtain ⟨hb, hrow⟩ := ih hhead' hchain.left_of_append hl
      refine ⟨fun s hs => ?_, fun i hi => ?_⟩
      · rcases List.mem_append.1 hs with hs | hs
        · exact ⟨(hb s hs).1.trans hstep.fst_le, (hb s hs).2.trans hstep.snd_le⟩
        · simp only [List.mem_singleton] at hs
          subst hs
          exact ⟨le_rfl, le_rfl⟩
      · by_cases hir : i ≤ r.1
        · obtain ⟨j, hj⟩ := hrow i hir
          exact ⟨j, List.mem_append_left _ hj⟩
        · have : i = q.1 := le_antisymm hi (by have := hstep.fst_le_succ; omega)
          exact ⟨q.2, by simp [this]⟩

/-- Every cell of a warping path to `(m,n)` lies in `[0,m] × [0,n]`. -/
theorem IsWarpingPath.bounds {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p)
    {q : ℕ × ℕ} (hq : q ∈ p) : q.1 ≤ m ∧ q.2 ≤ n :=
  (bounds_and_rows_aux hp.head hp.chain (e := (m, n)) hp.last).1 q hq

/-- Every row `i ≤ m` is visited by a warping path to `(m,n)`. -/
theorem IsWarpingPath.exists_mem_row {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p)
    {i : ℕ} (hi : i ≤ m) : ∃ j, (i, j) ∈ p :=
  (bounds_and_rows_aux hp.head hp.chain (e := (m, n)) hp.last).2 i hi

/-- The transpose of a warping path is a warping path. -/
theorem IsWarpingPath.swap {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p) :
    IsWarpingPath n m (p.map Prod.swap) where
  head := by rw [List.head?_map, hp.head]; rfl
  last := by rw [List.getLast?_map, hp.last]; rfl
  chain := (List.isChain_map Prod.swap).2 (hp.chain.imp fun _ _ h => h.swap)

/-- Every column `j ≤ n` is visited by a warping path to `(m,n)`. -/
theorem IsWarpingPath.exists_mem_col {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p)
    {j : ℕ} (hj : j ≤ n) : ∃ i, (i, j) ∈ p := by
  obtain ⟨i, hi⟩ := hp.swap.exists_mem_row hj
  obtain ⟨q, hq, hq'⟩ := List.mem_map.1 hi
  refine ⟨i, ?_⟩
  have : q = (i, j) := by
    rw [← Prod.swap_swap q, hq']
    rfl
  exact this ▸ hq

/-- A warping path ends at its last cell: `(m,n) ∈ p`. -/
theorem IsWarpingPath.last_mem {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p) :
    (m, n) ∈ p :=
  List.mem_of_getLast? hp.last

/-- A warping path starts at its first cell: `(0,0) ∈ p`. -/
theorem IsWarpingPath.head_mem {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p) :
    (0, 0) ∈ p :=
  List.mem_of_head? hp.head

/-- If `(m,n) ≠ (0,0)`, a warping path is `(0,0)` followed by a nonempty tail that contains
`(m,n)`. -/
theorem IsWarpingPath.eq_cons {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p)
    (hmn : (m, n) ≠ (0, 0)) : ∃ rest, p = (0, 0) :: rest ∧ (m, n) ∈ rest := by
  obtain ⟨a, rest, rfl⟩ : ∃ a rest, p = a :: rest := by
    cases p with
    | nil => exact absurd hp.head (by simp)
    | cons a rest => exact ⟨a, rest, rfl⟩
  have ha : a = (0, 0) := by simpa using hp.head
  subst ha
  refine ⟨rest, rfl, ?_⟩
  rcases List.mem_cons.1 hp.last_mem with h | h
  · exact absurd h hmn
  · exact h

end DTW

end
