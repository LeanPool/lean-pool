/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/

/- Modified by Lean Pool contributors for integration. -/
module

public import LeanPool.Zarankiewicz.Incidence
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin

/-! # Čulík's exact formula in the many-column range -/

public section

open Finset

namespace Zarankiewicz

/-- The extremal form of Čulík's many-column formula for oriented rectangles.
Once there are enough columns for `l` copies of each `r + 1`-set, every extra
column contributes `r` ones. This statement includes boundary sizes where
the forbidden rectangle cannot fit in the matrix. -/
theorem isGreatest_culik (m n r l : ℕ) (hr : r ≤ m)
    (hn : m.choose (r + 1) * l ≤ n) :
    IsGreatest {e : ℕ | ∃ B : Fin n → Finset (Fin m),
      (∀ A : Finset (Fin m), A.card = r + 1 → (univ.filter fun i => A ⊆ B i).card ≤ l) ∧
      ∑ i, (B i).card = e} (n * r + m.choose (r + 1) * l) := by
  classical
  constructor
  · let S := (univ : Finset (Fin m)).powersetCard (r + 1)
    let T := (S × Fin l) ⊕ Fin (n - m.choose (r + 1) * l)
    have hs : S.card = m.choose (r + 1) := by simp [S]
    have ht : Fintype.card T = n := by
      simp [T, hs, Nat.add_sub_of_le hn]
    let e := (Fintype.equivFinOfCardEq ht).symm
    obtain ⟨D, _, hD⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin m))) (by simpa using hr)
    let F : T → Finset (Fin m) := Sum.elim (fun p => p.1.val) (fun _ => D)
    refine ⟨fun i => F (e i), ?_, ?_⟩
    · intro A hA
      let a : S := ⟨A, mem_powersetCard.mpr ⟨subset_univ _, hA⟩⟩
      let f (j : Fin l) := e.symm (.inl (a, j))
      have hsub : (univ.filter fun i => A ⊆ F (e i)) ⊆ univ.image f := by
        intro i hi
        have ha := (mem_filter.mp hi).2
        cases he : e i with
        | inl p =>
          rcases p with ⟨b, j⟩
          rw [he] at ha
          have hb := (mem_powersetCard.mp b.property).2
          have hab : a = b := Subtype.ext (eq_of_subset_of_card_le ha (hb.trans hA.symm).le)
          exact mem_image.mpr ⟨j, mem_univ _, e.injective (by simp [f, hab, he])⟩
        | inr j =>
          rw [he] at ha
          have : A.card ≤ D.card := card_le_card ha
          omega
      exact (card_le_card hsub).trans (card_image_le.trans_eq (by simp))
    · rw [e.sum_comp (fun j => (F j).card)]
      have hdeg (p : S × Fin l) : (F (.inl p)).card = r + 1 :=
        (mem_powersetCard.mp p.1.property).2
      rw [Fintype.sum_sum_type (fun j : (S × Fin l) ⊕ Fin (n - m.choose (r + 1) * l) => (F j).card)]
      have hpad (j : Fin (n - m.choose (r + 1) * l)) : (F (.inr j)).card = r := hD
      simp only [hdeg, hpad, sum_const,
        card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hs, Nat.nsmul_eq_mul]
      rw [Nat.mul_add, Nat.sub_mul, Nat.mul_one]
      have := Nat.mul_le_mul_right r hn
      omega
  · rintro e ⟨B, h, rfl⟩
    simpa [Nat.add_comm, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)] using roman B r r l h

end Zarankiewicz
