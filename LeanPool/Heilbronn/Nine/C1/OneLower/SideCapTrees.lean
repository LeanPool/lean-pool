/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.C1.OneLower.SideCapTrees.Chunk0
public import LeanPool.Heilbronn.Nine.C1.OneLower.SideCapTrees.Chunk1
public import LeanPool.Heilbronn.Nine.C1.OneLower.SideCapTrees.Chunk2

/-! # The side cap cover: all cases

The 153 word cases, collected from the chunks, with the kernel-checked trees. -/

@[expose] public section

noncomputable section

namespace Heilbronn.Nine.C1OneLowerHex.TreesSideCap

open Cover C1OneLowerHex.Model

/-- All the cases with their trees. -/
noncomputable def allCases : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  chunk0 ++ chunk1 ++ chunk2

theorem allCases_ok : ∀ p ∈ allCases,
    checkTree (spec true p.1.1 p.1.2.1 p.1.2.2) [] p.2 = true := by
  intro p hp
  simp only [allCases, List.mem_append, or_assoc] at hp
  rcases hp with hp | hp | hp
  exacts [chunk0_ok p hp, chunk1_ok p hp, chunk2_ok p hp]

/-- The cases covered. -/
def caseKeys : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 6), (0, 0, 7), (0, 0, 8), (0, 0, 9), (0, 0, 10), (0, 0, 11), (0, 0, 12), (0, 0, 13),
    (0, 0, 14), (0, 0, 15), (0, 0, 16), (0, 0, 17), (0, 1, 3), (0, 1, 4), (0, 1, 11), (0, 1, 12),
    (0, 2, 3), (0, 2, 4), (0, 2, 11), (0, 2, 12), (0, 2, 16), (0, 3, 6), (0, 3, 7), (0, 3, 8),
    (0, 3, 9), (0, 3, 10), (0, 3, 11), (0, 3, 12), (0, 3, 13), (0, 3, 14), (0, 3, 15), (0, 3, 16),
    (0, 3, 17), (0, 4, 7), (0, 4, 8), (0, 4, 9), (0, 4, 10), (0, 4, 12), (0, 4, 13), (0, 4, 14),
    (0, 4, 15), (0, 4, 16), (0, 4, 17), (0, 5, 6), (0, 5, 7), (0, 5, 8), (0, 5, 9), (0, 5, 10),
    (0, 5, 11), (0, 5, 12), (0, 5, 13), (0, 5, 14), (0, 5, 15), (0, 5, 16), (0, 5, 17), (0, 8, 11),
    (0, 8, 12), (0, 10, 11), (0, 10, 12), (0, 10, 16), (1, 0, 1), (1, 0, 2), (1, 0, 6), (1, 0, 7),
    (1, 0, 8), (1, 0, 9), (1, 0, 10), (1, 0, 11), (1, 0, 12), (1, 0, 13), (1, 0, 14), (1, 0, 15),
    (1, 0, 16), (1, 0, 17), (1, 1, 3), (1, 1, 4), (1, 1, 11), (1, 1, 12), (1, 2, 3), (1, 2, 4),
    (1, 2, 11), (1, 2, 12), (1, 2, 16), (1, 3, 11), (1, 3, 12), (1, 3, 13), (1, 3, 14), (1, 3, 15),
    (1, 3, 16), (1, 3, 17), (1, 4, 16), (1, 4, 17), (1, 5, 11), (1, 5, 16), (1, 8, 11), (1, 10, 11),
    (1, 10, 16), (2, 0, 1), (2, 0, 2), (2, 0, 6), (2, 0, 7), (2, 0, 8), (2, 0, 9), (2, 0, 10),
    (2, 1, 3), (2, 1, 4), (2, 1, 6), (2, 1, 7), (2, 2, 3), (2, 2, 4), (2, 2, 6), (2, 2, 7),
    (2, 3, 6), (2, 3, 7), (2, 3, 8), (2, 3, 9), (2, 3, 10), (2, 5, 6), (2, 6, 8), (2, 6, 10),
    (3, 0, 1), (3, 0, 2), (3, 0, 6), (3, 0, 7), (3, 0, 8), (3, 0, 9), (3, 0, 10), (3, 1, 3),
    (3, 1, 4), (3, 1, 6), (3, 1, 7), (3, 2, 3), (3, 2, 4), (3, 2, 6), (3, 2, 7), (3, 2, 9),
    (3, 3, 6), (3, 3, 7), (3, 3, 8), (3, 3, 9), (3, 3, 10), (3, 4, 7), (3, 4, 8), (3, 4, 9),
    (3, 4, 10), (3, 5, 6), (3, 5, 7), (3, 5, 9), (3, 6, 8), (3, 6, 10), (3, 7, 8), (3, 7, 10),
    (3, 9, 10)]

theorem caseKeys_eq : allCases.map Prod.fst = caseKeys := by decide +kernel

theorem trees_ok : ∀ x ∈ caseKeys, ∃ T, checkTree (spec true x.1 x.2.1 x.2.2) [] T = true := by
  intro x hx
  rw [← caseKeys_eq] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact ⟨p.2, allCases_ok p hp⟩

end Heilbronn.Nine.C1OneLowerHex.TreesSideCap
