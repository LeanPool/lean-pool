/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.OrderedMaskCorners
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Basic

/-! # An actual ordered interpolation of two finite masks -/

@[expose] public section

namespace ART

/-- Construct the finite ordered interpolation. Each successive mask is
unchanged or flips its actual next label; the endpoint identities are proved. -/
theorem exists_ordered_mask_interpolation {N : ℕ} (S T : Finset (Fin N)) :
    ∃ mix : ℕ → Finset (Fin N), mix 0 = S ∧ mix N = T ∧
      (∀ cut k, k ∈ mix cut ↔ if k.val < cut then k ∈ T else k ∈ S) ∧
      ∀ cut (hcut : cut < N), mix (cut + 1) = mix cut ∨
        mix (cut + 1) = if (⟨cut, hcut⟩ : Fin N) ∈ mix cut then
          (mix cut).erase ⟨cut, hcut⟩ else insert ⟨cut, hcut⟩ (mix cut) := by
  classical
  let mix := fun cut => (Finset.univ : Finset (Fin N)).filter
    (fun k => if k.val < cut then k ∈ T else k ∈ S)
  have hmix (cut : ℕ) (k : Fin N) :
      k ∈ mix cut ↔ if k.val < cut then k ∈ T else k ∈ S := by
    simp only [mix, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨mix, ?_, ?_, hmix, ?_⟩
  · apply Finset.ext
    intro k
    simpa only [Nat.not_lt_zero, ite_false] using hmix 0 k
  · apply Finset.ext
    intro k
    simpa only [ite_eq_left k.isLt] using hmix N k
  · intro cut hcut
    let j : Fin N := ⟨cut, hcut⟩
    obtain ⟨U, hU, hmem⟩ := exists_single_label_membership_update (mix cut) T j
    have hUeq : U = mix (cut + 1) := by
      apply Finset.ext
      intro k
      rw [hmem k, hmix (cut + 1) k]
      by_cases hkj : k = j
      · subst k
        have hj : j.val < cut + 1 := by dsimp only [j]; omega
        simp only [ite_eq_left hj, ite_true]
      · have hval : k.val ≠ cut := by
          intro heq
          exact hkj (Fin.ext heq)
        have hcompare : k.val < cut ↔ k.val < cut + 1 := by omega
        simp only [ite_eq_right hkj, hmix cut k, hcompare]
    exact hU.elim (fun h => Or.inl (hUeq.symm.trans h))
      (fun h => Or.inr (hUeq.symm.trans h))

end ART
