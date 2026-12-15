/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SpinTuples

/-! Injectivity of the odd-grade forbidden-minor map. -/

@[expose] public section

open Set Matrix
open scoped BigOperators

namespace C113

variable {F : Type*} [Field F]

/-- The odd-degree left-boundary forbidden rows determine the localized input. -/
theorem odd_left_forbidden_minors_detect {n k p : ℕ} (hn : 2 * k ≤ n) (hk : 0 < k)
    (hp : Odd p) (R : Matrix (Fin (2 * n)) (Fin (2 * n)) F)
    (hminor : ∀ {r c : Fin (2 * k) → Fin (2 * n)}, StrictMono r → StrictMono c →
      (R.submatrix r c).det ≠ 0)
    (f : powersetCard (Fin (2 * k)) p → F)
    (h : ∀ r : Fin p → Fin (2 * n), StrictMono r → ¬ JWFitsWidth (tupleSites r) k →
      ∑ j, (R.submatrix r (intervalMajorana (a := 0) (show 0 + k ≤ n by omega) ∘
        subsetOrder j)).det * f j =
        0) : f = 0 := by
  let row := leftBoundaryTail hn
  let col := intervalMajorana (a := 0) (show 0 + k ≤ n by omega)
  have hr : StrictMono row := intervalMajorana_strictMono (by omega)
  have hc : StrictMono col := intervalMajorana_strictMono (by omega)
  apply ordered_minors_detect (R.submatrix row col) (hminor hr hc) f
  intro u
  simpa only [Matrix.submatrix_submatrix] using
    h (row ∘ subsetOrder u) (hr.comp (subsetOrder u).strictMono)
      (odd_left_tail_tuple_forbidden hn hk hp (subsetOrder u))

private theorem block_submatrix_det_ne_zero {N l q : ℕ} (R : Matrix (Fin N) (Fin N) F)
    (hminor : ∀ {d} {r c : Fin d → Fin N}, Function.Injective r → Function.Injective c →
      (R.submatrix r c).det ≠ 0)
    (r c : Fin l ⊕ Fin q → Fin N) (hr : Function.Injective r) (hc : Function.Injective c) :
    (R.submatrix r c).det ≠ 0 := by
  have hh := hminor (hr.comp finSumFinEquiv.symm.injective) (hc.comp finSumFinEquiv.symm.injective)
  simpa only [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self] using hh

/-- Sorting the selected rows multiplies all minors with those rows by the same unit sign. -/
private theorem unsort_rows_sum_eq_zero {n d : ℕ}
    {ι : Type*} [Fintype ι] (R : Matrix (Fin n) (Fin n) F)
    (r : Fin d → Fin n) (c : ι → Fin d → Fin n) (f : ι → F)
    (h : ∑ j, (R.submatrix (r ∘ Tuple.sort r) (c j)).det * f j =
        0) :
    ∑ j, (R.submatrix r (c j)).det * f j = 0 := by
  let σ := Tuple.sort r
  let z : F := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
  have hz : z ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [z, hs]
  have hdet (j : ι) : (R.submatrix (r ∘ σ) (c j)).det = z * (R.submatrix r (c j)).det := by
    change ((R.submatrix r (c j)).submatrix σ id).det = _
    exact Matrix.det_permute σ _
  change ∑ j, (R.submatrix (r ∘ σ) (c j)).det * f j = 0 at h
  simp_rw [hdet, mul_assoc, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left hz

/-- The two physical neighbors give the forbidden Schur detector for every odd input.
The column order is the full left prefix, followed by the occupied interval indices. -/
theorem odd_interior_forbidden_minors_detect {n a k p : ℕ} (hi : a + k < n) (ha : 0 < a)
    (R : Matrix (Fin (2 * n)) (Fin (2 * n)) F)
    (hminor : ∀ {d} {r c : Fin d → Fin (2 * n)}, Function.Injective r → Function.Injective c →
      (R.submatrix r c).det ≠ 0)
    (f : powersetCard (Fin (2 * k)) p → F)
    (h : ∀ r : Fin (2 * a + p) → Fin (2 * n), StrictMono r → ¬ JWFitsWidth (tupleSites r) k →
      ∑ j, (R.submatrix r (oddInteriorCols hi.le (subsetOrder j) ∘ finSumFinEquiv.symm)).det * f j =
        0) :
    f = 0 := by
  let pre := oddInputPrefix (n := n) (show a ≤ n by omega)
  let moved := interiorPrefixRow hi
  let middle := intervalMajorana hi.le
  let P := R.submatrix moved pre
  let B := R.submatrix moved middle
  let C := R.submatrix middle pre
  let D := R.submatrix middle middle
  let S := Matrix.fromBlocks P B C D
  have hP : P.det ≠ 0 := hminor (interiorPrefixRow_strictMono hi).injective
    (fun _ _ e => Fin.ext (congrArg (fun x : Fin (2 * n) => x.val) e))
  have hSdef : S = R.submatrix (oddInteriorRows hi id) (oddInteriorCols hi.le id) := by
    ext (i | i) (j | j) <;> rfl
  have hS : S.det ≠ 0 := by
    rw [hSdef]
    apply block_submatrix_det_ne_zero R @hminor _ _
      (oddInteriorRows_injective hi Function.injective_id)
    intro i j hij
    apply finSumFinEquiv.injective
    apply (oddInteriorCols_strictMono hi.le id strictMono_id).injective
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hij
  apply odd_prefix_forbidden_detect P B C D hP hS f
  intro u
  let r := oddInteriorRows hi (subsetOrder u) ∘ finSumFinEquiv.symm
  let c (j : powersetCard (Fin (2 * k)) p) :=
    oddInteriorCols hi.le (subsetOrder j) ∘ finSumFinEquiv.symm
  have hr : Function.Injective r :=
    (oddInteriorRows_injective hi (subsetOrder u).injective).comp finSumFinEquiv.symm.injective
  have hrs : StrictMono (r ∘ Tuple.sort r) :=
    (Tuple.monotone_sort r).strictMono_of_injective (hr.comp (Tuple.sort r).injective)
  have hforb : ¬ JWFitsWidth (tupleSites (r ∘ Tuple.sort r)) k := by
    rw [tupleSites_comp_perm]
    exact odd_interior_tuple_forbidden hi ha (subsetOrder u)
  have hd (j : powersetCard (Fin (2 * k)) p) :
      (S.submatrix (Sum.map id (subsetOrder u)) (Sum.map id (subsetOrder j))).det =
        (R.submatrix r (c j)).det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm,
      hSdef, Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
    congr 1
    ext i j'
    simp only [Matrix.submatrix_apply, Function.comp_apply, r, c]
    generalize ei : (finSumFinEquiv : Fin (2 * a) ⊕ Fin p ≃ Fin (2 * a + p)).symm i = ii
    generalize ej : (finSumFinEquiv : Fin (2 * a) ⊕ Fin p ≃ Fin (2 * a + p)).symm j' = jj
    rcases ii with ii | ii <;> rcases jj with jj | jj <;> rfl
  change ∑ j, (S.submatrix (Sum.map id (subsetOrder u)) (Sum.map id (subsetOrder j))).det * f j = 0
  simp only [hd]
  exact unsort_rows_sum_eq_zero R r c f (h _ hrs hforb)

end C113
