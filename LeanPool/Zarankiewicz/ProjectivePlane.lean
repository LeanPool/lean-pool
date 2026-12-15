/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/

/- Modified by Lean Pool contributors for integration. -/
module

public import Mathlib.Combinatorics.Configuration
public import LeanPool.Zarankiewicz.Equality

/-! # Projective planes attain the rectangle-free incidence bound -/

public section

open Finset

namespace Configuration.ProjectivePlane

variable (P L : Type*) [Membership P L] [ProjectivePlane P L] [Finite P] [Fintype L]

/-- Among all matrices indexed by the points and lines of a finite projective
plane of order `q` avoiding an all-ones square of side two, the largest number
of ones is `(q² + q + 1)(q + 1)`. The point-line incidence matrix attains it.
This extends Reiman's finite-field construction to arbitrary finite projective planes. -/
theorem isGreatest_rectangleFree :
    IsGreatest {e : ℕ | ∃ B : L → Finset P,
      (¬ ∃ (A : Finset P) (T : Finset L), A.card = 2 ∧ T.card = 2 ∧ ∀ i ∈ T, A ⊆ B i) ∧
        ∑ i, (B i).card = e}
      ((order P L ^ 2 + order P L + 1) * (order P L + 1)) := by
  classical
  let : Fintype P := Fintype.ofFinite P
  let D (i : L) : Finset P := univ.filter (fun p => p ∈ i)
  have uniform (i : L) : (D i).card = order P L + 1 := by
    simpa [D, pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      pointCount_eq P i
  have balanced (A : Finset P) (hA : A.card = 2) :
      (univ.filter fun i => A ⊆ D i).card = 1 := by
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hA
    obtain ⟨i, hi, hu⟩ := HasLines.existsUnique_line P L x y hxy
    have hf : (univ.filter fun j => {x, y} ⊆ D j) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, insert_subset_iff, singleton_subset_iff,
        D, mem_singleton]
      exact ⟨hu j, fun h => h ▸ hi⟩
    rw [hf, card_singleton]
  have weight : ∑ i, (D i).card = (order P L ^ 2 + order P L + 1) * (order P L + 1) := by
    simp only [uniform, sum_const, card_univ, Nat.nsmul_eq_mul, card_lines P L]
  constructor
  · exact ⟨D, (Zarankiewicz.codegree_le_iff_no_rectangle D 2 1).1
      (fun A h => (balanced A h).le), weight⟩
  · rintro e ⟨B, hB, rfl⟩
    exact (Zarankiewicz.sum_card_le_of_design B D _ 1 1 (by omega)
      ((Zarankiewicz.codegree_le_iff_no_rectangle B 2 1).2 hB) uniform balanced).trans_eq weight

end Configuration.ProjectivePlane
