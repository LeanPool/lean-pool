/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.HexBoardAuxBasic
public import Mathlib.Data.List.Chain

/-!
# Reachability labels for the Hex board

A true cell connected to the first-coordinate-zero side has label `0`;
other true cells have label `2`. A false cell connected to the
second-coordinate-zero side has label `1`; other false cells have label `3`.
Adjacent cells have compatible labels, because monochromatic reachability
extends across an edge. If neither crossing exists, these labels satisfy
the impossible boundary conditions from `HexBoardAuxBasic`.

`Reach` records ordinary finite monochromatic paths; `reach_list` converts
its constructors to the list witnesses required by the statement of `hexBoard`.
-/

@[expose] public section
namespace AhlbergHoffman.Strict.Improvement.HexBoardAux

/-- The cells of the finite board with horizontal and vertical index bounds `m` and `n`. -/
abbrev Cell (m n : ℕ) := Fin (m + 1) × Fin (n + 1)

/-- Adjacency in the triangular lattice. -/
def Adj {m n : ℕ} (p q : Cell m n) : Prop :=
  (((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (1, 0) ∨
    ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (-1, 0) ∨
    ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (0, 1) ∨
    ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (0, -1) ∨
    ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (1, 1) ∨
    ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (-1, -1))

lemma adj_symm {m n : ℕ} {p q : Cell m n} (h : Adj p q) : Adj q p := by
  simp only [Adj, Prod.mk.injEq] at *
  omega

/-- A monochromatic path from the designated starting side. -/
inductive Reach {m n : ℕ} (c : Cell m n → Bool) (b : Bool)
    (d : Cell m n → ℕ) : Cell m n → Prop
  | start (p) : c p = b → d p = 0 → Reach c b d p
  | step (p q) : Reach c b d p → Adj p q → c q = b → Reach c b d q

lemma reach_color {m n : ℕ} {c : Cell m n → Bool} {b d p}
    (h : Reach c b d p) : c p = b := by
  cases h with
  | start _ hc _ => exact hc
  | step _ _ _ _ hc => exact hc

lemma reach_list {m n : ℕ} {c : Cell m n → Bool} {b d p}
    (h : Reach c b d p) :
    ∃ l : List (Cell m n), l ≠ [] ∧ (∀ q ∈ l, c q = b) ∧
      l.head?.map d = some 0 ∧ l.getLast? = some p ∧ l.IsChain Adj := by
  induction h with
  | start p hc hd =>
    exact ⟨[p], by simp, by simpa using hc, by simpa using hd, rfl, by simp⟩
  | step p q _ hpq hc ih =>
    obtain ⟨l, hl, hcolor, hhead, hlast, hchain⟩ := ih
    refine ⟨l ++ [q], by simp, ?_, ?_, by simp, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hcolor r hr
      · simpa only [List.mem_singleton.mp hr] using hc
    · rwa [List.head?_append_of_ne_nil _ hl]
    · apply List.isChain_append.mpr
      refine ⟨hchain, by simp, ?_⟩
      simp only [hlast, List.head?_cons, Option.mem_some_iff]
      intro a ha b hb
      subst a
      subst b
      exact hpq

/-- Label cells by colour and connection to their starting side. -/
noncomputable def label {m n : ℕ} (c : Cell m n → Bool) (p : Cell m n) : Fin 4 := by
  classical
  exact if c p = true then
    if Reach c true (fun p => p.1.val) p then 0 else 2
  else if Reach c false (fun p => p.2.val) p then 1 else 3

lemma label_compatible {m n : ℕ} (c : Cell m n → Bool) {p q : Cell m n}
    (hpq : Adj p q) : Compatible (label c p) (label c q) := by
  classical
  have hblack : c p = true → c q = true →
      (Reach c true (fun p => p.1.val) p ↔ Reach c true (fun p => p.1.val) q) := by
    intro hp hq
    exact ⟨fun h => Reach.step p q h hpq hq,
      fun h => Reach.step q p h (adj_symm hpq) hp⟩
  have hwhite : c p = false → c q = false →
      (Reach c false (fun p => p.2.val) p ↔ Reach c false (fun p => p.2.val) q) := by
    intro hp hq
    exact ⟨fun h => Reach.step p q h hpq hq,
      fun h => Reach.step q p h (adj_symm hpq) hp⟩
  unfold Compatible label
  cases hp : c p <;> cases hq : c q <;>
    simp only [hp, hq, Bool.false_eq_true, ↓reduceIte] at *
  all_goals split_ifs <;> simp_all

lemma label_zero_iff {m n : ℕ} (c : Cell m n → Bool) (p : Cell m n) :
    label c p = 0 ↔ Reach c true (fun p => p.1.val) p := by
  classical
  by_cases h : Reach c true (fun p => p.1.val) p
  · simp [label, reach_color h, h]
  · cases hc : c p <;> simp only [label, hc, h, Bool.false_eq_true, ↓reduceIte]
    all_goals first | decide | (split_ifs <;> decide)

lemma label_one_iff {m n : ℕ} (c : Cell m n → Bool) (p : Cell m n) :
    label c p = 1 ↔ Reach c false (fun p => p.2.val) p := by
  classical
  by_cases h : Reach c false (fun p => p.2.val) p
  · simp [label, reach_color h, h]
  · cases hc : c p <;> simp only [label, hc, h, Bool.false_eq_true, ↓reduceIte]
    all_goals first | decide | (split_ifs <;> decide)

lemma label_left {m n : ℕ} (c : Cell m n → Bool) (p : Cell m n)
    (hp : p.1.val = 0) : label c p ≠ 2 := by
  classical
  cases hc : c p
  · simp only [label, hc, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> decide
  · have h := Reach.start (c := c) (b := true) (d := fun p => p.1.val) p hc hp
    simp [label, hc, h]

lemma label_bottom {m n : ℕ} (c : Cell m n → Bool) (p : Cell m n)
    (hp : p.2.val = 0) : label c p ≠ 3 := by
  classical
  cases hc : c p
  · have h := Reach.start (c := c) (b := false) (d := fun p => p.2.val) p hc hp
    simp [label, hc, h]
  · simp only [label, hc, ↓reduceIte]
    split_ifs <;> decide

/-- Clamp natural coordinates to the finite board. -/
def cell (m n i j : ℕ) : Cell m n :=
  (⟨min i m, by omega⟩, ⟨min j n, by omega⟩)

lemma cell_fst (m n i j : ℕ) (hi : i ≤ m) : (cell m n i j).1.val = i := by
  exact Nat.min_eq_left hi

lemma cell_snd (m n i j : ℕ) (hj : j ≤ n) : (cell m n i j).2.val = j := by
  exact Nat.min_eq_left hj

lemma cell_horizontal (m n i j : ℕ) (hi : i < m) (hj : j ≤ n) :
    Adj (cell m n i j) (cell m n (i + 1) j) := by
  apply Or.inl
  apply Prod.ext <;>
    simp only [cell, Nat.min_eq_left (by omega : i ≤ m),
      Nat.min_eq_left (by omega : i + 1 ≤ m), Nat.min_eq_left hj] <;> omega

lemma cell_vertical (m n i j : ℕ) (hi : i ≤ m) (hj : j < n) :
    Adj (cell m n i j) (cell m n i (j + 1)) := by
  apply Or.inr; apply Or.inr; apply Or.inl
  apply Prod.ext <;>
    simp only [cell, Nat.min_eq_left hi,
      Nat.min_eq_left (by omega : j ≤ n), Nat.min_eq_left (by omega : j + 1 ≤ n)] <;> omega

lemma cell_diagonal (m n i j : ℕ) (hi : i < m) (hj : j < n) :
    Adj (cell m n i j) (cell m n (i + 1) (j + 1)) := by
  apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
  apply Prod.ext <;>
    simp only [cell, Nat.min_eq_left (by omega : i ≤ m),
      Nat.min_eq_left (by omega : i + 1 ≤ m), Nat.min_eq_left (by omega : j ≤ n),
      Nat.min_eq_left (by omega : j + 1 ≤ n)] <;> omega

/-- At least one colour reaches its opposite side. -/
theorem exists_reach (m n : ℕ) (c : Cell m n → Bool) :
    (∃ p, Reach c true (fun p => p.1.val) p ∧ p.1.val = m) ∨
    (∃ p, Reach c false (fun p => p.2.val) p ∧ p.2.val = n) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hr, ht⟩ := h
  apply boundary_impossible m n (fun i j => label c (cell m n i j))
  · intro i hi j hj
    exact label_compatible c (cell_horizontal m n i j hi hj)
  · intro i hi j hj
    exact label_compatible c (cell_vertical m n i j hi hj)
  · intro i hi j hj
    exact label_compatible c (cell_diagonal m n i j hi hj)
  · intro j hj
    exact label_left c _ (cell_fst m n 0 j (by omega))
  · intro j hj he
    exact hr _ ((label_zero_iff c _).mp he) (cell_fst m n m j le_rfl)
  · intro i hi
    exact label_bottom c _ (cell_snd m n i 0 (by omega))
  · intro i hi he
    exact ht _ ((label_one_iff c _).mp he) (cell_snd m n i n le_rfl)

end AhlbergHoffman.Strict.Improvement.HexBoardAux
