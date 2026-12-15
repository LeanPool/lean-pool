/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct

/-! Products for the undamped (hard, z=0) physical exterior at the
*same* mesh degree n on F,G,F+G. Unlike the one-body same-grade inequality,
this does not dilute the sum by dividing by 2; there is no soft field. -/
public section
open Set
open scoped Pointwise
namespace C181Broader

theorem hardRoof_grade_add {d n : ℕ} {F G : Set (Fin d → ℝ)}
    {k j : LaurentModes d} (hk : k ∈ fixedCellLaurentGrade F n)
    (hj : j ∈ fixedCellLaurentGrade G n) : k + j ∈ fixedCellLaurentGrade (F + G) n := by
  obtain ⟨x, hx, ex⟩ := Set.mem_smul_set.mp hk
  obtain ⟨y, hy, ey⟩ := Set.mem_smul_set.mp hj
  apply Set.mem_smul_set.mpr
  refine ⟨x + y, Set.add_mem_add hx hy, ?_⟩
  rw [smul_add, ex, ey]
  funext i
  exact (Int.cast_add _ _).symm

private theorem forget_body {d n : ℕ} {B : Set (Fin d → ℝ)} {k : LaurentModes d}
    {p : LaurentCoeffs d} (hp : fixedCellMonic B n k p) :
    fixedCellMonic univ n k p := by
  refine ⟨hp.1, ?_⟩
  intro i hi
  obtain ⟨x, _, eq⟩ := Set.mem_smul_set.mp (hp.2 i hi).1
  exact ⟨Set.mem_smul_set.mpr ⟨x, mem_univ _, eq⟩, (hp.2 i hi).2⟩

/-- Actual products have the true leading coefficient and the same-degree
sum-body support. The measured norm is the undamped hard exterior sup on the
*identical* exterior E. No positivity-of-infimum hypothesis is needed here. -/
theorem hardRoof_same_grade_product {d n : ℕ} {F G : Set (Fin d → ℝ)}
    {E : Set (UnitAddTorus (Fin d))} (hE : IsCompact E) (hne : E.Nonempty)
    {k j : LaurentModes d} {p q : LaurentCoeffs d}
    (hp : fixedCellMonic F n k p) (hq : fixedCellMonic G n j q) :
    fixedCellMonic (F + G) n (k + j) (p * q) ∧
    fixedCellHardSup E (p * q) ≤ fixedCellHardSup E p * fixedCellHardSup E q := by
  obtain ⟨global, bound⟩ := fixedCell_monic_mul_hard_sup convex_univ hE hne
    (forget_body hp) (forget_body hq)
  refine ⟨⟨global.1, ?_⟩, bound⟩
  intro w hw
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
    ((AddMonoidAlgebra.support_coeff_mul_subset p q) hw)
  exact ⟨hab ▸ hardRoof_grade_add (hp.2 a ha).1 (hq.2 b hb).1, (global.2 w hw).2⟩

end C181Broader
