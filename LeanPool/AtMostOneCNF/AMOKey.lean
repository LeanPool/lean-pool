/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.AtMostOneCNF.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Majority closure and the square-root bound on forced inputs -/

@[expose] public section

namespace KPS2603.Step

/-- Coordinatewise majority of three Boolean assignments. -/
def maj3 {V : Type*} (β1 β2 β3 : V → Bool) : V → Bool :=
  fun v => (β1 v && β2 v) || (β1 v && β3 v) || (β2 v && β3 v)

theorem maj3_12 {V : Type*} {β1 β2 β3 : V → Bool} {v : V} {b : Bool}
    (h1 : β1 v = b) (h2 : β2 v = b) : maj3 β1 β2 β3 v = b := by
  simp only [maj3, h1, h2]
  cases b <;> cases β3 v <;> rfl

theorem maj3_13 {V : Type*} {β1 β2 β3 : V → Bool} {v : V} {b : Bool}
    (h1 : β1 v = b) (h3 : β3 v = b) : maj3 β1 β2 β3 v = b := by
  simp only [maj3, h1, h3]
  cases b <;> cases β2 v <;> rfl

theorem maj3_23 {V : Type*} {β1 β2 β3 : V → Bool} {v : V} {b : Bool}
    (h2 : β2 v = b) (h3 : β3 v = b) : maj3 β1 β2 β3 v = b := by
  simp only [maj3, h2, h3]
  cases b <;> cases β1 v <;> rfl

theorem bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

/-- The least-forced-literal argument in Step 2 of Le's proof.
`X` is a family of assignments closed under
coordinatewise majority; every index `j ∈ S` carries two literals `p j`, `q j`; some member of
`X` makes both true, and no member of `X` makes the four literals of two distinct indices true.
`I b` is the set of indices whose two literals force the literal `b`. If `I a` has the least
cardinality among the sets `I (p j)`, `I (q j)`, then `|I a|² ≤ |S|`. -/
theorem key_lemma {V ι : Type*}
    (X : Set (V → Bool))
    (hmaj : ∀ β1 ∈ X, ∀ β2 ∈ X, ∀ β3 ∈ X, maj3 β1 β2 β3 ∈ X)
    (S : Finset ι) (p q : ι → V × Bool)
    (hone : ∀ j ∈ S, ∃ β ∈ X, β (p j).1 = (p j).2 ∧ β (q j).1 = (q j).2)
    (htwo : ∀ j ∈ S, ∀ l ∈ S, j ≠ l → ∀ β ∈ X,
        ¬ (β (p j).1 = (p j).2 ∧ β (q j).1 = (q j).2 ∧
            β (p l).1 = (p l).2 ∧ β (q l).1 = (q l).2))
    (I : V × Bool → Finset ι)
    (hI : ∀ b j, j ∈ I b ↔
        j ∈ S ∧ ∀ β ∈ X, β (p j).1 = (p j).2 → β (q j).1 = (q j).2 → β b.1 = b.2)
    (a : V × Bool)
    (hmin : ∀ j ∈ S, (I a).card ≤ (I (p j)).card ∧ (I a).card ≤ (I (q j)).card) :
    (I a).card * (I a).card ≤ S.card := by
  classical
  -- Claim A: one of the two literals of `j ∈ I a` alone forces `a`.
  have claimA : ∀ j ∈ I a, (∀ β ∈ X, β (p j).1 = (p j).2 → β a.1 = a.2) ∨
      (∀ β ∈ X, β (q j).1 = (q j).2 → β a.1 = a.2) := by
    intro j hj
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    push Not at h1 h2
    obtain ⟨β1, hβ1, hp1, ha1⟩ := h1
    obtain ⟨β2, hβ2, hq2, ha2⟩ := h2
    obtain ⟨hjS, hja⟩ := (hI a j).mp hj
    obtain ⟨β3, hβ3, hp3, hq3⟩ := hone j hjS
    have hμ := hmaj β1 hβ1 β2 hβ2 β3 hβ3
    have h := hja _ hμ (maj3_13 hp1 hp3) (maj3_23 hq2 hq3)
    have h' : maj3 β1 β2 β3 a.1 = !a.2 :=
      maj3_12 (bool_eq_not_of_ne ha1) (bool_eq_not_of_ne ha2)
    rw [h] at h'
    cases hb : a.2 <;> simp [hb] at h'
  -- name the forcing literal `P j` and the other one `Q j`
  obtain ⟨P, Q, hPa, hPQ, hPm, hQm⟩ : ∃ P Q : ι → V × Bool,
      (∀ j ∈ I a, ∀ β ∈ X, β (P j).1 = (P j).2 → β a.1 = a.2) ∧
      (∀ j, ∀ β : V → Bool, (β (P j).1 = (P j).2 ∧ β (Q j).1 = (Q j).2) ↔
          (β (p j).1 = (p j).2 ∧ β (q j).1 = (q j).2)) ∧
      (∀ j, P j = p j ∨ P j = q j) ∧ (∀ j, Q j = p j ∨ Q j = q j) := by
    refine ⟨fun j => if (∀ β ∈ X, β (p j).1 = (p j).2 → β a.1 = a.2) then p j else q j,
      fun j => if (∀ β ∈ X, β (p j).1 = (p j).2 → β a.1 = a.2) then q j else p j,
      ?_, ?_, ?_, ?_⟩
    · intro j hj β hβ h
      by_cases hg : ∀ β ∈ X, β (p j).1 = (p j).2 → β a.1 = a.2
      · simp only [ite_eq_left hg] at h
        exact hg β hβ h
      · simp only [ite_eq_right hg] at h
        exact (claimA j hj).resolve_left hg β hβ h
    · intro j β
      by_cases hg : ∀ β ∈ X, β (p j).1 = (p j).2 → β a.1 = a.2
      · simp only [ite_eq_left hg]
      · simp only [ite_eq_right hg]
        exact and_comm
    · intro j
      by_cases hg : ∀ β ∈ X, β (p j).1 = (p j).2 → β a.1 = a.2
      · left; simp only [ite_eq_left hg]
      · right; simp only [ite_eq_right hg]
    · intro j
      by_cases hg : ∀ β ∈ X, β (p j).1 = (p j).2 → β a.1 = a.2
      · right; simp only [ite_eq_left hg]
      · left; simp only [ite_eq_right hg]
  have hsubS : ∀ b, I b ⊆ S := fun b j hj => ((hI b j).mp hj).1
  have hminP : ∀ j ∈ S, (I a).card ≤ (I (P j)).card := by
    intro j hj
    rcases hPm j with h | h <;> rw [h]
    · exact (hmin j hj).1
    · exact (hmin j hj).2
  have hminQ : ∀ j ∈ S, (I a).card ≤ (I (Q j)).card := by
    intro j hj
    rcases hQm j with h | h <;> rw [h]
    · exact (hmin j hj).1
    · exact (hmin j hj).2
  -- Consequence: `I (P j) = I a` for `j ∈ I a`.
  have hIP : ∀ j ∈ I a, I (P j) = I a := by
    intro j hj
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨hlS, hl'⟩ := (hI (P j) l).mp hl
      exact (hI a l).mpr ⟨hlS, fun β hβ hp hq => hPa j hj β hβ (hl' β hβ hp hq)⟩
    · exact hminP j (hsubS a hj)
  -- Claim B
  have claimB : ∀ j ∈ I a, ∀ l ∈ I a, j ≠ l → ∀ β ∈ X,
      ¬ (β (Q j).1 = (Q j).2 ∧ β (Q l).1 = (Q l).2) := by
    intro j hj l hl hjl β1 hβ1 ⟨hQj1, hQl1⟩
    have hjS := hsubS a hj
    have hlS := hsubS a hl
    obtain ⟨β2, hβ2, hp2, hq2⟩ := hone j hjS
    obtain ⟨β3, hβ3, hp3, hq3⟩ := hone l hlS
    obtain ⟨hPj2, hQj2⟩ := (hPQ j β2).mpr ⟨hp2, hq2⟩
    obtain ⟨hPl3, hQl3⟩ := (hPQ l β3).mpr ⟨hp3, hq3⟩
    -- `l ∈ I (P j)` and `j ∈ I (P l)`
    have hl' : l ∈ I (P j) := by rw [hIP j hj]; exact hl
    have hj' : j ∈ I (P l) := by rw [hIP l hl]; exact hj
    have hPj3 : β3 (P j).1 = (P j).2 := ((hI (P j) l).mp hl').2 β3 hβ3 hp3 hq3
    have hPl2 : β2 (P l).1 = (P l).2 := ((hI (P l) j).mp hj').2 β2 hβ2 hp2 hq2
    have hμ := hmaj β1 hβ1 β2 hβ2 β3 hβ3
    obtain ⟨h1, h2⟩ := (hPQ j (maj3 β1 β2 β3)).mp ⟨maj3_23 hPj2 hPj3, maj3_12 hQj1 hQj2⟩
    obtain ⟨h3, h4⟩ := (hPQ l (maj3 β1 β2 β3)).mp ⟨maj3_23 hPl2 hPl3, maj3_13 hQl1 hQl3⟩
    exact htwo j hjS l hlS hjl _ hμ ⟨h1, h2, h3, h4⟩
  -- Claim C: the sets `I (Q j)`, `j ∈ I a`, are pairwise disjoint.
  have claimC : ∀ j ∈ I a, ∀ l ∈ I a, j ≠ l → Disjoint (I (Q j)) (I (Q l)) := by
    intro j hj l hl hjl
    rw [Finset.disjoint_left]
    intro t htj htl
    obtain ⟨htS, htj'⟩ := (hI (Q j) t).mp htj
    obtain ⟨-, htl'⟩ := (hI (Q l) t).mp htl
    obtain ⟨β, hβ, hp, hq⟩ := hone t htS
    exact claimB j hj l hl hjl β hβ ⟨htj' β hβ hp hq, htl' β hβ hp hq⟩
  calc (I a).card * (I a).card = (I a).card • (I a).card := (Nat.nsmul_eq_mul _ _).symm
    _ ≤ ∑ j ∈ I a, (I (Q j)).card :=
        Finset.card_nsmul_le_sum _ _ _ fun j hj => hminQ j (hsubS a hj)
    _ = ((I a).biUnion fun j => I (Q j)).card := (Finset.card_biUnion claimC).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ => hsubS (Q j))

end KPS2603.Step

end
