/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordDelete

/-! # Core Best Caps -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
theorem coreBestCaps {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hAB : Disjoint A B)
    (n r α β : ℤ) (hr : r = α + β) (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β)
    (hp : 0 < score G A B n) (hbest : bestCore G (A ∪ B ∪ C) A B n)
    (DA DB : ℤ) (hDA : DA = β + (α * β - err G A B) / (r - 1))
    (hDB : DB = α + (α * β - err G A B) / (r - 1)) :
    (0 < DA ∧ DA ≤ r ∧ err G A B ≤ DA * (r - DA)) ∧
      (0 < DB ∧ DB ≤ r ∧ err G A B ≤ DB * (r - DB)) ∧
      (∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ DA) ∧
      (∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ DB) := by
  have hscore : score G A B n = α * β - err G A B := by
    unfold score
    rw [ha, hb]
    ring
  have hpos : err G A B < α * β :=
    sub_pos.mp (hscore ▸ hp)
  have hpos' : err G A B < β * α := by rw [mul_comm β α]; exact hpos
  have hAb := coord_bounds α β r (err G A B) hα hβ hr.symm (err_nonneg G A B) hpos
  have hBb := coord_bounds β α r (err G A B) hβ hα (by omega) (err_nonneg G A B) hpos'
  rw [←hDA] at hAb
  rw [mul_comm β α, ←hDB] at hBb
  have hAS : A ⊆ A ∪ B ∪ C := subset_union_left.trans subset_union_left
  have hBS : B ⊆ A ∪ B ∪ C := subset_union_right.trans subset_union_left
  obtain ⟨hAd, hBd⟩ := coord_delta ho (A ∪ B ∪ C) A B n α β r hAS hBS hAB hα hβ
    hr.symm ha hb hbest
  rw [←hDA] at hAd
  rw [←hDB] at hBd
  exact ⟨hAb, hBb, hAd, hBd⟩

end Fdf
