/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/

/- Modified by Lean Pool contributors for integration. -/
module

public import LeanPool.Zarankiewicz.Incidence

/-! # Sharpness on seven rows and seven columns -/

public section

open Finset

namespace Zarankiewicz

/-- The translates of the cyclic difference set {0,1,3} in ℤ/7ℤ. -/
def fanoColumn (i : Fin 7) : Finset (Fin 7) := {i, i + 1, i + 3}

@[simp] theorem mem_fanoColumn {i x : Fin 7} :
    x ∈ fanoColumn i ↔ x = i ∨ x = i + 1 ∨ x = i + 3 := by
  simp [fanoColumn]

private theorem fano_pair_check :
    ∀ x y : Fin 7, x ≠ y →
      (univ.filter fun i => {x, y} ⊆ fanoColumn i).card = 1 := by decide +kernel

/-- Every two points lie on exactly one column. -/
theorem fano_pair (A : Finset (Fin 7)) (h : A.card = 2) :
    (univ.filter fun i => A ⊆ fanoColumn i).card = 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h
  exact fano_pair_check x y hxy

/-- The maximum number of ones in a rectangle-free 7 × 7 matrix is 21. -/
theorem isGreatest_fano : IsGreatest
    {e : ℕ | ∃ B : Fin 7 → Finset (Fin 7),
      (∀ A : Finset (Fin 7), A.card = 2 → (univ.filter fun i => A ⊆ B i).card ≤ 1) ∧
      ∑ i, (B i).card = e} 21 := by
  constructor
  · exact ⟨fanoColumn, fun A h => (fano_pair A h).le, by decide⟩
  · rintro e ⟨B, h, rfl⟩
    have hu := roman B 3 1 1 h
    simp [Nat.choose_succ_succ] at hu
    omega

end Zarankiewicz
