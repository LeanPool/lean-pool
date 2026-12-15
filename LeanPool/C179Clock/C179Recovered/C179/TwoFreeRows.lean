/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.PrivateRows
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! # Two Free Rows

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
variable {K : Type*} [Field K]
/-- Two unselected rows can be reduced simultaneously to zero in the two
base columns using the same anchor rows. The proof separates proportional
(rank-one) and independent (rank-two) columns rather than assuming full rank. -/
theorem two_free_rows (A B : Rows → K) (anchor : A 0 ≠ 0) :
    ∃ (q r s : Rows) (l m : Rows → K),
      r ≠ 0 ∧ s ≠ 0 ∧ r ≠ q ∧ s ≠ q ∧ r ≠ s ∧
      (∀ i, A i=l i*A 0+m i*A q) ∧ (∀ i, B i=l i*B 0+m i*B q) := by
  let Δ := fun q => A 0*B q-B 0*A q
  by_cases H : ∃ q, Δ q ≠ 0
  · obtain ⟨q,hq⟩ := H
    have non : q ≠ 0 := by rintro rfl;exact hq (by simp [Δ,mul_comm])
    obtain ⟨r,s,hr0,hs0,hrq,hsq,hrs⟩ := (show ∀ j : Rows, j ≠ 0 →
      ∃ k l : Rows, k ≠ 0 ∧ l ≠ 0 ∧ k ≠ j ∧ l ≠ j ∧ k ≠ l by decide) q non
    refine ⟨q,r,s,(fun i => (A i*B q-B i*A q)/Δ q),(fun i => (A 0*B i-B 0*A i)/Δ q),
      hr0,hs0,hrq,hsq,hrs,?_,?_⟩
    all_goals intro i;field_simp [hq];dsimp [Δ];ring
  · push Not at H
    refine ⟨1,2,3,fun i => A i/A 0,fun _ => 0,by decide,by decide,by decide,by decide,by
      decide,?_,?_⟩
    · intro i;field_simp [anchor];ring
    · intro i
      have h := H i
      dsimp [Δ] at h
      field_simp [anchor];linear_combination h
end C179
