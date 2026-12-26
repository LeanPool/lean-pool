/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurPoly
public import Mathlib.LinearAlgebra.Vandermonde

import all LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurPoly
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination

/-!
# Branching rule, bialternant formula and hook-content formula

For `x : Fin d → R` and a Young diagram `μ` with at most `d` rows, we prove the classical
bialternant formula
`s_μ(x) · det (x_i ^ (d - 1 - j)) = det (x_i ^ (μ_j + d - 1 - j))`
by induction on `d`, using only the branching rule for semistandard tableaux and column
elimination in the alternant (no Lindström–Gessel–Viennot, no Hillman–Grassl).
Evaluating at `x_i = X ^ i` in `ℝ[X]`, cancelling the common power of `1 - X` and setting
`X = 1` gives the Weyl dimension formula, from which the hook-content formula follows by the
Frobenius hook product.

## Main definitions

* `Lieb.Interlaces ν μ`: `μ / ν` is a horizontal strip, `μ_{i+1} ≤ ν_i ≤ μ_i`.
* `Lieb.alternantMatrix μ x`, `Lieb.vandermondeRev x`: the matrices `(x_i ^ (μ_j + d - 1 - j))`
  and `(x_i ^ (d - 1 - j))`.
* `Lieb.shiftedRowLen μ d j = μ_j + (d - 1 - j)`.
* `Lieb.hookLength μ c`, `Lieb.boxContent c`, and `Lieb.hookDim μ = |μ|! / ∏ h(c)`.

## Main results

* `schurPoly_succ_eq_sum_interlacing`: the branching rule
  `s_μ(x_0, …, x_d) = ∑_{ν ≺ μ} x_d ^ (|μ| - |ν|) s_ν(x_0, …, x_{d-1})`.
* `det_pow_succ`: column elimination for `det (x_i ^ e_j)` with `e` decreasing.
* `schurPoly_mul_vandermonde`: the bialternant formula.
* `schurPoly_ones_eq_weyl`: the Weyl dimension formula for `s_μ(1^d)`.
* `prod_hookLength_eq`: the Frobenius hook product `∏ h(c) · ∏_{i<j} (a_i - a_j) = ∏ a_i!`.
* `schurPoly_ones_eq_hookContent`: `s_μ(1^d) · ∏ h(c) = ∏ (d + c(c))`.
* `factorial_mul_schurPoly_div_le_one`: the constant `K_d(μ)` in `paper/paper.tex` is at most
  `1`.
-/

public section

namespace Lieb

open Finset

/-! ### Young diagram helpers -/

namespace YoungAux

theorem rowLen_eq_zero_iff (μ : YoungDiagram) (m : ℕ) : μ.rowLen m = 0 ↔ μ.colLen 0 ≤ m := by
  have h := (μ.mem_iff_lt_rowLen (i := m) (j := 0)).symm.trans μ.mem_iff_lt_colLen
  omega

theorem ext_rowLen {μ ν : YoungDiagram} (h : ∀ i, μ.rowLen i = ν.rowLen i) : μ = ν :=
  SetLike.ext fun c => by
    obtain ⟨i, j⟩ := c
    rw [μ.mem_iff_lt_rowLen, ν.mem_iff_lt_rowLen, h]

theorem rowLen_le_of_le {ν μ : YoungDiagram} (h : ν ≤ μ) (i : ℕ) : ν.rowLen i ≤ μ.rowLen i := by
  by_contra hc
  have h1 : (i, μ.rowLen i) ∈ ν := ν.mem_iff_lt_rowLen.2 (not_le.1 hc)
  exact lt_irrefl _ (μ.mem_iff_lt_rowLen.1 (IsMemLE.le_iff_mem_imp_mem.1 h h1))

theorem le_of_rowLen_le {ν μ : YoungDiagram} (h : ∀ i, ν.rowLen i ≤ μ.rowLen i) : ν ≤ μ :=
  IsMemLE.le_iff_mem_imp_mem.2 fun c hc => by
    obtain ⟨i, j⟩ := c
    rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
    exact lt_of_lt_of_le hc (h i)

theorem mem_cells_iff_range (μ : YoungDiagram) {m : ℕ} (hm : μ.colLen 0 ≤ m) (p : ℕ × ℕ) :
    p ∈ μ.cells ↔ p.1 ∈ range m ∧ p.2 ∈ range (μ.rowLen p.1) := by
  obtain ⟨i, j⟩ := p
  rw [YoungDiagram.mem_cells, mem_range, mem_range, ← YoungDiagram.mem_iff_lt_rowLen]
  refine ⟨fun h => ⟨lt_of_lt_of_le (μ.mem_iff_lt_colLen.1
    (μ.up_left_mem le_rfl (Nat.zero_le j) h)) hm, h⟩, fun h => h.2⟩

theorem prod_cells {M : Type*} [CommMonoid M] (μ : YoungDiagram) {m : ℕ} (hm : μ.colLen 0 ≤ m)
    (f : ℕ × ℕ → M) :
    ∏ c ∈ μ.cells, f c = ∏ i ∈ range m, ∏ j ∈ range (μ.rowLen i), f (i, j) :=
  prod_finset_product _ _ _ (mem_cells_iff_range μ hm)

theorem card_eq_sum_rowLen (μ : YoungDiagram) {m : ℕ} (hm : μ.colLen 0 ≤ m) :
    μ.card = ∑ i ∈ range m, μ.rowLen i := by
  rw [YoungDiagram.card, card_eq_sum_ones,
    sum_finset_product _ (range m) (fun i => range (μ.rowLen i)) (mem_cells_iff_range μ hm)]
  simp

end YoungAux

/-! ### Interlacing -/

/-- `ν` interlaces `μ` when `μ / ν` is a horizontal strip: `μ_{i+1} ≤ ν_i ≤ μ_i` for all `i`. -/
@[expose] def Interlaces (ν μ : YoungDiagram) : Prop :=
  ν ≤ μ ∧ ∀ i, μ.rowLen (i + 1) ≤ ν.rowLen i

noncomputable instance (μ : YoungDiagram) : Fintype {ν // Interlaces ν μ} :=
  Fintype.ofInjective
    (fun ν => (⟨ν.val.cells, mem_powerset.2 (YoungDiagram.cells_subset_iff.2 ν.property.1)⟩ :
      μ.cells.powerset))
    (by
      intro a b h
      have h' : a.val.cells = b.val.cells := congrArg Subtype.val h
      exact Subtype.ext (SetLike.ext fun c => by
        rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells, h']))

namespace ssytBounded

variable {μ : YoungDiagram} {d : ℕ}

/-- The cells of `μ` whose entry in `T` is below `d`. -/
@[expose] def lowerShape (T : ssytBounded μ (d + 1)) : YoungDiagram where
  cells := μ.cells.filter fun c => T.val c.1 c.2 < d
  isLowerSet := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
    rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at ha ⊢
    have hb : (b1, b2) ∈ μ := μ.up_left_mem h1 h2 ha.1
    refine ⟨hb, lt_of_le_of_lt ?_ ha.2⟩
    exact (T.val.row_weak_of_le h2 (μ.up_left_mem h1 le_rfl ha.1)).trans (T.val.col_weak h1 ha.1)

theorem mem_lowerShape (T : ssytBounded μ (d + 1)) {c : ℕ × ℕ} :
    c ∈ lowerShape T ↔ c ∈ μ ∧ T.val c.1 c.2 < d := by
  rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells]
  exact Finset.mem_filter

theorem interlaces_lowerShape (T : ssytBounded μ (d + 1)) : Interlaces (lowerShape T) μ := by
  refine ⟨IsMemLE.le_iff_mem_imp_mem.2 fun c hc => ((mem_lowerShape T).1 hc).1, fun i => ?_⟩
  by_contra hc
  set j := (lowerShape T).rowLen i
  have h1 : (i + 1, j) ∈ μ := μ.mem_iff_lt_rowLen.2 (not_le.1 hc)
  have h2 : (i, j) ∉ lowerShape T := fun h => lt_irrefl _ ((lowerShape T).mem_iff_lt_rowLen.1 h)
  have h3 : (i, j) ∈ μ := μ.up_left_mem (Nat.le_succ i) le_rfl h1
  have h4 := T.val.col_strict (Nat.lt_add_one i) h1
  have h5 := T.property _ ((μ.mem_cells _).2 h1)
  exact h2 ((mem_lowerShape T).2 ⟨h3, by simp only at h5 ⊢; omega⟩)

/-- `lowerShape` as an element of the interlacing subtype. -/
def lowerShapeI (T : ssytBounded μ (d + 1)) : {ν // Interlaces ν μ} :=
  ⟨lowerShape T, interlaces_lowerShape T⟩

/-- Extend a tableau of an interlacing shape `ν` by filling `μ / ν` with the label `d`. -/
@[expose] def extend {ν : YoungDiagram} (hν : Interlaces ν μ) (S : ssytBounded ν d) :
    ssytBounded μ (d + 1) :=
  ⟨{ entry := fun i j => if (i, j) ∈ ν then S.val i j else if (i, j) ∈ μ then d else 0
     row_weak' := by
       intro i j1 j2 hj h
       by_cases h2 : (i, j2) ∈ ν
       · have h1 : (i, j1) ∈ ν := ν.up_left_mem le_rfl hj.le h2
         simp only [h1, h2, ↓reduceIte]
         exact S.val.row_weak hj h2
       · simp only [h2, h, ↓reduceIte]
         split_ifs with h1
         · exact (S.property _ ((ν.mem_cells _).2 h1)).le
         · exact le_rfl
         · exact Nat.zero_le _
     col_strict' := by
       intro i1 i2 j hi h
       by_cases h2 : (i2, j) ∈ ν
       · have h1 : (i1, j) ∈ ν := ν.up_left_mem hi.le le_rfl h2
         simp only [h1, h2, ↓reduceIte]
         exact S.val.col_strict hi h2
       · have h3 : (i1 + 1, j) ∈ μ := μ.up_left_mem hi le_rfl h
         have h1 : (i1, j) ∈ ν := ν.mem_iff_lt_rowLen.2
           (lt_of_lt_of_le (μ.mem_iff_lt_rowLen.1 h3) (hν.2 i1))
         simp only [h1, h2, h, ↓reduceIte]
         exact S.property _ ((ν.mem_cells _).2 h1)
     zeros' := by
       intro i j h
       have h' : (i, j) ∉ ν := fun h' => h (IsMemLE.le_iff_mem_imp_mem.1 hν.1 h')
       simp only [h, h', ↓reduceIte] },
    fun c hc => by
      change (if (c.1, c.2) ∈ ν then S.val c.1 c.2 else if (c.1, c.2) ∈ μ then d else 0) < d + 1
      have hc' : (c.1, c.2) ∈ μ := (μ.mem_cells _).1 hc
      split_ifs with h1
      · exact Nat.lt_succ_of_lt (S.property _ ((ν.mem_cells _).2 h1))
      · exact Nat.lt_succ_self d⟩

theorem extend_apply {ν : YoungDiagram} (hν : Interlaces ν μ) (S : ssytBounded ν d) (i j : ℕ) :
    (extend hν S).val i j = if (i, j) ∈ ν then S.val i j else if (i, j) ∈ μ then d else 0 :=
  rfl

theorem lowerShape_extend {ν : YoungDiagram} (hν : Interlaces ν μ) (S : ssytBounded ν d) :
    lowerShape (extend hν S) = ν := by
  refine SetLike.ext fun c => ?_
  obtain ⟨i, j⟩ := c
  rw [mem_lowerShape, extend_apply]
  by_cases h1 : (i, j) ∈ ν
  · simp only [h1, ↓reduceIte, iff_true]
    exact ⟨IsMemLE.le_iff_mem_imp_mem.1 hν.1 h1, S.property _ ((ν.mem_cells _).2 h1)⟩
  · simp only [h1, iff_false, ↓reduceIte]
    rintro ⟨hμ, hlt⟩
    rw [ite_eq_left hμ] at hlt
    exact lt_irrefl _ hlt

/-- Restrict a tableau `T` to a shape `ν` consisting exactly of the cells with entry `< d`. -/
@[expose] def restrictTo (ν : YoungDiagram) (T : ssytBounded μ (d + 1))
    (hT : ∀ c, c ∈ ν ↔ c ∈ μ ∧ T.val c.1 c.2 < d) : ssytBounded ν d :=
  ⟨{ entry := fun i j => if (i, j) ∈ ν then T.val i j else 0
     row_weak' := by
       intro i j1 j2 hj h
       have h1 : (i, j1) ∈ ν := ν.up_left_mem le_rfl hj.le h
       simp only [h1, h, ↓reduceIte]
       exact T.val.row_weak hj ((hT _).1 h).1
     col_strict' := by
       intro i1 i2 j hi h
       have h1 : (i1, j) ∈ ν := ν.up_left_mem hi.le le_rfl h
       simp only [h1, h, ↓reduceIte]
       exact T.val.col_strict hi ((hT _).1 h).1
     zeros' := by
       intro i j h
       simp only [h, ↓reduceIte] },
    fun c hc => by
      change (if (c.1, c.2) ∈ ν then T.val c.1 c.2 else 0) < d
      have hc' : (c.1, c.2) ∈ ν := (ν.mem_cells _).1 hc
      rw [ite_eq_left hc']
      exact ((hT _).1 hc').2⟩

/-- For a fixed interlacing shape `ν`, tableaux of `ν` with entries `< d` are in bijection with
tableaux of `μ` with entries `≤ d` whose entries `< d` occupy exactly `ν`. -/
def fiberEquiv (ν : {ν // Interlaces ν μ}) :
    ssytBounded ν.val d ≃ {T : ssytBounded μ (d + 1) // lowerShapeI T = ν} where
  toFun S := ⟨extend ν.property S, Subtype.ext (lowerShape_extend ν.property S)⟩
  invFun T := restrictTo ν.val T.val fun c => by
    rw [← mem_lowerShape]
    have h := congrArg Subtype.val T.property
    exact (by rw [← h]; rfl : c ∈ ν.val ↔ c ∈ lowerShape T.val)
  left_inv S := by
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    change (if (i, j) ∈ ν.val then (extend ν.property S).val i j else 0) = S.val i j
    rw [extend_apply]
    by_cases h : (i, j) ∈ ν.val
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact (S.val.zeros h).symm
  right_inv T := by
    have hT : ∀ c, c ∈ ν.val ↔ c ∈ μ ∧ T.val.val c.1 c.2 < d := fun c => by
      rw [← mem_lowerShape]
      have h := congrArg Subtype.val T.property
      exact (by rw [← h]; rfl : c ∈ ν.val ↔ c ∈ lowerShape T.val)
    apply Subtype.ext
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    change (if (i, j) ∈ ν.val then (if (i, j) ∈ ν.val then T.val.val i j else 0)
      else if (i, j) ∈ μ then d else 0) = T.val.val i j
    by_cases h : (i, j) ∈ ν.val
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      by_cases hμ : (i, j) ∈ μ
      · rw [ite_eq_left hμ]
        have h1 := T.val.property _ ((μ.mem_cells _).2 hμ)
        have h2 : ¬ T.val.val i j < d := fun h2 => h ((hT _).2 ⟨hμ, h2⟩)
        simp only at h1
        omega
      · rw [ite_eq_right hμ, T.val.val.zeros hμ]

end ssytBounded

section Branching

variable {R : Type*} [CommSemiring R] {d : ℕ}

/-- Extension of `x : Fin d → R` to `ℕ` by `1`. -/
@[expose] def extendFun (x : Fin d → R) (n : ℕ) : R :=
  if h : n < d then x ⟨n, h⟩ else 1

theorem prod_label_eq_prod_cells {μ : YoungDiagram} (T : ssytBounded μ d) (x : Fin d → R) :
    ∏ c : μ.cells, x (T.label c) = ∏ c ∈ μ.cells, extendFun x (T.val c.1 c.2) := by
  rw [← Finset.prod_coe_sort μ.cells]
  refine prod_congr rfl fun c _ => ?_
  simp only [extendFun, dite_eq_left (T.property c.val c.property)]
  rfl

theorem prod_label_extend {μ ν : YoungDiagram} (hν : Interlaces ν μ) (S : ssytBounded ν d)
    (x : Fin (d + 1) → R) :
    ∏ c : μ.cells, x ((ssytBounded.extend hν S).label c) =
      x (Fin.last d) ^ (μ.card - ν.card) * ∏ c : ν.cells, (x ∘ Fin.castSucc) (S.label c) := by
  classical
  have hsub : ν.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.2 hν.1
  rw [prod_label_eq_prod_cells, prod_label_eq_prod_cells, ← prod_sdiff hsub]
  congr 1
  · rw [YoungDiagram.card, YoungDiagram.card, ← card_sdiff_of_subset hsub, ← prod_const]
    refine prod_congr rfl fun c hc => ?_
    rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
    rw [ssytBounded.extend_apply, ite_eq_right hc.2, ite_eq_left hc.1, extendFun,
      dite_eq_left (Nat.lt_succ_self d)]
    rfl
  · refine prod_congr rfl fun c hc => ?_
    have hc' : (c.1, c.2) ∈ ν := (ν.mem_cells _).1 hc
    have hS := S.property _ hc
    rw [ssytBounded.extend_apply, ite_eq_left hc', extendFun, extendFun, dite_eq_left hS,
      dite_eq_left (Nat.lt_succ_of_lt hS)]
    rfl

/-- **Branching rule**: removing the cells labelled `d` from a tableau with labels `≤ d`. -/
theorem schurPoly_succ_eq_sum_interlacing (μ : YoungDiagram) (x : Fin (d + 1) → R) :
    schurPoly μ x = ∑ ν : {ν // Interlaces ν μ},
      x (Fin.last d) ^ (μ.card - ν.val.card) * schurPoly ν.val (x ∘ Fin.castSucc) := by
  classical
  unfold schurPoly
  rw [← Fintype.sum_fiberwise ssytBounded.lowerShapeI]
  refine Fintype.sum_congr _ _ fun ν => ?_
  rw [mul_sum]
  exact (Fintype.sum_equiv (ssytBounded.fiberEquiv ν) _ _
    fun S => (prod_label_extend ν.property S x).symm).symm

end Branching

/-! ### A column-elimination identity for power matrices -/

section Determinant

variable {R : Type*} [CommRing R]

theorem sub_mul_sum_Ico (u y : R) {a b : ℕ} (hab : b ≤ a) :
    (u - y) * ∑ k ∈ Ico b a, y ^ (a - 1 - k) * u ^ k = u ^ a - y ^ (a - b) * u ^ b := by
  rw [sum_Ico_eq_sum_range]
  have h1 : ∑ k ∈ range (a - b), y ^ (a - 1 - (b + k)) * u ^ (b + k) =
      u ^ b * ∑ k ∈ range (a - b), u ^ k * y ^ (a - b - 1 - k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [show a - 1 - (b + k) = a - b - 1 - k by omega, pow_add]
    ring
  have h2 := geom_sum₂_mul u y (a - b)
  have h3 : u ^ a = u ^ b * u ^ (a - b) := by rw [← pow_add]; congr 1; omega
  rw [h1]
  linear_combination u ^ b * h2 - h3

/-- Column elimination for the matrix `(x_i ^ e_j)`: subtracting `y^{e_j - e_{j+1}}` times
column `j + 1` from column `j`, where `y = x_d`, and expanding along the last row and
by multilinearity in the columns. -/
theorem det_pow_succ {d : ℕ} (e : Fin (d + 1) → ℕ) (he : ∀ j : Fin d, e j.succ ≤ e j.castSucc)
    (x : Fin (d + 1) → R) :
    (Matrix.of fun i j => x i ^ e j).det =
      (∏ i : Fin d, (x i.castSucc - x (Fin.last d))) * (x (Fin.last d) ^ e (Fin.last d) *
        ∑ r ∈ Fintype.piFinset (fun j : Fin d => Ico (e j.succ) (e j.castSucc)),
          (∏ j, x (Fin.last d) ^ (e j.castSucc - 1 - r j)) *
            (Matrix.of fun i j => x i.castSucc ^ r j).det) := by
  classical
  set y := x (Fin.last d) with hy
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) R := Matrix.of fun i j => x i ^ e j with hM
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) R := Matrix.of fun p q =>
    if p = q then 1 else if (p : ℕ) = q + 1 then -(y ^ (e q - e p)) else 0
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U ?_]
    · simp [U]
    · intro p q hpq
      have hpq' : p < q := hpq
      have h1 : p ≠ q := ne_of_lt hpq'
      have h2 : (p : ℕ) ≠ q + 1 := by
        have := Fin.lt_def.1 hpq'
        omega
      simp only [U, Matrix.of_apply, h1, h2, ↓reduceIte]
  let M' : Matrix (Fin (d + 1)) (Fin (d + 1)) R := Matrix.of fun i q =>
    Fin.lastCases (x i ^ e (Fin.last d))
      (fun j : Fin d => x i ^ e j.castSucc - y ^ (e j.castSucc - e j.succ) * x i ^ e j.succ) q
  have hMU : M * U = M' := by
    ext i q
    rw [Matrix.mul_apply]
    induction q using Fin.lastCases with
    | last =>
      rw [Fintype.sum_eq_single (Fin.last d)]
      · simp [M, U, M']
      · intro p hp
        have h2 : (p : ℕ) ≠ (Fin.last d : ℕ) + 1 := by
          have := p.isLt
          simp only [Fin.val_last]
          omega
        simp only [U, Matrix.of_apply, hp, h2, ↓reduceIte, mul_zero]
    | cast j =>
      have hne : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
      rw [Fintype.sum_eq_add j.castSucc j.succ hne]
      · have h2 : ((j.succ : Fin (d + 1)) : ℕ) = (j.castSucc : Fin (d + 1)) + 1 := by simp
        simp only [M, U, M', Matrix.of_apply, Fin.lastCases_castSucc, hne.symm, h2,
          ↓reduceIte, mul_one, mul_neg]
        ring
      · rintro p ⟨hp1, hp2⟩
        have h2 : (p : ℕ) ≠ (j.castSucc : Fin (d + 1)) + 1 := by
          intro h
          exact hp2 (Fin.ext (by simpa using h))
        simp only [U, Matrix.of_apply, hp1, h2, ↓reduceIte, mul_zero]
  have hdet : M.det = M'.det := by
    rw [← hMU, Matrix.det_mul, hU, mul_one]
  -- expand along the last row
  have hlast : M'.det = y ^ e (Fin.last d) * (M'.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.det_succ_row M' (Fin.last d), Fin.sum_univ_castSucc]
    have h0 : ∀ j : Fin d, M' (Fin.last d) j.castSucc = 0 := by
      intro j
      simp only [M', Matrix.of_apply, Fin.lastCases_castSucc]
      rw [← hy, ← pow_add, Nat.sub_add_cancel (he j), sub_self]
    simp only [h0, mul_zero, zero_mul, sum_const_zero, zero_add, Fin.succAbove_last]
    have hsign : ((-1 : R) ^ ((Fin.last d : ℕ) + (Fin.last d : ℕ))) = 1 :=
      Even.neg_one_pow ⟨_, rfl⟩
    rw [hsign, one_mul]
    simp [M', hy]
  let C : Matrix (Fin d) (Fin d) R := Matrix.of fun i j =>
    ∑ k ∈ Ico (e j.succ) (e j.castSucc), y ^ (e j.castSucc - 1 - k) * x i.castSucc ^ k
  have hsub : M'.submatrix Fin.castSucc Fin.castSucc =
      Matrix.diagonal (fun i : Fin d => x i.castSucc - y) * C := by
    ext i j
    simp only [Matrix.submatrix_apply, M', Matrix.of_apply, Fin.lastCases_castSucc,
      Matrix.diagonal_mul, C]
    rw [sub_mul_sum_Ico _ _ (he j)]
  have hC : C.det = ∑ r ∈ Fintype.piFinset (fun j : Fin d => Ico (e j.succ) (e j.castSucc)),
      (∏ j, y ^ (e j.castSucc - 1 - r j)) * (Matrix.of fun i j => x i.castSucc ^ r j).det := by
    rw [← Matrix.det_transpose]
    have hT : C.transpose = fun j => ∑ k ∈ Ico (e j.succ) (e j.castSucc),
        y ^ (e j.castSucc - 1 - k) • (fun i : Fin d => x i.castSucc ^ k) := by
      ext j i
      simp [C, Matrix.transpose_apply, Finset.sum_apply, smul_eq_mul]
    rw [hT]
    change (Matrix.detRowAlternating : (Fin d → R) [⋀^Fin d]→ₗ[R] R).toMultilinearMap _ = _
    rw [MultilinearMap.map_sum_finset]
    refine sum_congr rfl fun r _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, ← Matrix.det_transpose]
    rfl
  rw [hdet, hlast, hsub, Matrix.det_mul, Matrix.det_diagonal, hC]
  ring

end Determinant

/-! ### Young diagrams from row-length functions -/

namespace YoungAux

theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  Nat.eq_zero_of_not_pos fun h =>
    YoungDiagram.notMem_bot _ ((⊥ : YoungDiagram).mem_iff_lt_rowLen.2 h)

theorem eq_bot_of_colLen_eq_zero {μ : YoungDiagram} (h : μ.colLen 0 = 0) : μ = ⊥ :=
  ext_rowLen fun i => by rw [rowLen_bot, rowLen_eq_zero_iff]; omega

theorem mem_rowFunCells {w : ℕ → ℕ} (hw : Antitone w) {n : ℕ} (hn : w n = 0) (c : ℕ × ℕ) :
    c ∈ ((range n) ×ˢ (range (w 0))).filter (fun c => c.2 < w c.1) ↔ c.2 < w c.1 := by
  rw [mem_filter, mem_product, mem_range, mem_range]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, lt_of_lt_of_le h (hw (Nat.zero_le _))⟩, h⟩⟩
  by_contra hc
  have := hw (not_lt.1 hc)
  omega

/-- The Young diagram with row lengths `w i`, for `w` antitone and vanishing at `n`. -/
@[expose] def ofRowFun (w : ℕ → ℕ) (hw : Antitone w) (n : ℕ) (hn : w n = 0) : YoungDiagram where
  cells := ((range n) ×ˢ (range (w 0))).filter (fun c => c.2 < w c.1)
  isLowerSet := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
    rw [Finset.mem_coe, mem_rowFunCells hw hn] at ha ⊢
    exact lt_of_le_of_lt h2 (lt_of_lt_of_le ha (hw h1))

theorem rowLen_ofRowFun (w : ℕ → ℕ) (hw : Antitone w) (n : ℕ) (hn : w n = 0) (i : ℕ) :
    (ofRowFun w hw n hn).rowLen i = w i :=
  eq_of_forall_lt_iff fun j => by
    rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
    exact mem_rowFunCells hw hn (i, j)

end YoungAux

/-! ### The bialternant formula -/

section Bialternant

variable {R : Type*} [CommRing R]

/-- The alternant `det (x_i ^ (μ_j + d - 1 - j))`, as a matrix. -/
@[expose] def alternantMatrix {d : ℕ} (μ : YoungDiagram) (x : Fin d → R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => x i ^ (μ.rowLen j + (d - 1 - j))

/-- The Vandermonde matrix `(x_i ^ (d - 1 - j))`, with decreasing exponents. -/
@[expose] def vandermondeRev {d : ℕ} (x : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => x i ^ (d - 1 - j)

theorem alternantMatrix_bot {d : ℕ} (x : Fin d → R) :
    alternantMatrix ⊥ x = vandermondeRev x := by
  ext i j
  simp [alternantMatrix, vandermondeRev, YoungAux.rowLen_bot]

/-- Re-indexing the column expansion of `det_pow_succ` by interlacing shapes. -/
theorem sum_piFinset_eq_sum_interlacing (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d + 1)
    (e : Fin (d + 1) → ℕ) (he : ∀ j, e j = μ.rowLen j + (d - j)) (y : R)
    (F : (Fin d → ℕ) → R) :
    y ^ e (Fin.last d) * ∑ r ∈ Fintype.piFinset (fun j : Fin d => Ico (e j.succ) (e j.castSucc)),
        (∏ j, y ^ (e j.castSucc - 1 - r j)) * F r =
      ∑ ν : {ν // Interlaces ν μ}, if ν.val.colLen 0 ≤ d then
        y ^ (μ.card - ν.val.card) * F (fun j => ν.val.rowLen j + (d - 1 - j)) else 0 := by
  classical
  rw [← sum_filter, mul_sum]
  symm
  refine sum_bij (fun ν _ => fun j : Fin d => ν.val.rowLen j + (d - 1 - j)) ?_ ?_ ?_ ?_
  · intro ν hν
    rw [Fintype.mem_piFinset]
    intro j
    have h1 := ν.property.2 j
    have h2 := YoungAux.rowLen_le_of_le ν.property.1 j
    have hj := j.isLt
    rw [mem_Ico, he, he, Fin.val_succ, Fin.val_castSucc]
    omega
  · intro ν₁ h₁ ν₂ h₂ h
    rw [mem_filter] at h₁ h₂
    refine Subtype.ext (YoungAux.ext_rowLen fun i => ?_)
    by_cases hi : i < d
    · have := congrFun h ⟨i, hi⟩
      simp only at this
      omega
    · rw [(YoungAux.rowLen_eq_zero_iff _ _).2 (by omega),
        (YoungAux.rowLen_eq_zero_iff _ _).2 (by omega)]
  · intro r hr
    rw [Fintype.mem_piFinset] at hr
    let w : ℕ → ℕ := fun k => if h : k < d then r ⟨k, h⟩ - (d - 1 - k) else 0
    have hw1 : ∀ k, w k ≤ μ.rowLen k := by
      intro k
      by_cases hk : k < d
      · have hrk := hr ⟨k, hk⟩
        simp only [mem_Ico, he, Fin.val_succ, Fin.val_castSucc] at hrk
        simp only [w, hk, ↓reduceDIte]
        omega
      · simp only [w, hk, ↓reduceDIte, Nat.zero_le]
    have hw2 : ∀ k, μ.rowLen (k + 1) ≤ w k := by
      intro k
      by_cases hk : k < d
      · have hrk := hr ⟨k, hk⟩
        simp only [mem_Ico, he, Fin.val_succ, Fin.val_castSucc] at hrk
        simp only [w, hk, ↓reduceDIte]
        omega
      · rw [(YoungAux.rowLen_eq_zero_iff _ _).2 (by omega)]
        exact Nat.zero_le _
    have hw : Antitone w := antitone_nat_of_succ_le fun k => (hw1 (k + 1)).trans (hw2 k)
    have hwd : w d = 0 := by simp [w]
    let ν := YoungAux.ofRowFun w hw d hwd
    have hν : Interlaces ν μ :=
      ⟨YoungAux.le_of_rowLen_le fun k => by rw [YoungAux.rowLen_ofRowFun]; exact hw1 k,
        fun k => by rw [YoungAux.rowLen_ofRowFun]; exact hw2 k⟩
    refine ⟨⟨ν, hν⟩, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, (YoungAux.rowLen_eq_zero_iff _ _).1 ?_⟩
      rw [YoungAux.rowLen_ofRowFun, hwd]
    · funext j
      have hrj := hr j
      simp only [mem_Ico, he, Fin.val_succ, Fin.val_castSucc] at hrj
      have hj := j.isLt
      simp only [ν, YoungAux.rowLen_ofRowFun, w, j.isLt, ↓reduceDIte, Fin.eta]
      omega
  · intro ν hν
    rw [mem_filter] at hν
    have hle : ∀ i, ν.val.rowLen i ≤ μ.rowLen i := YoungAux.rowLen_le_of_le ν.property.1
    have h1 : ∀ j : Fin d, e j.castSucc - 1 - (ν.val.rowLen j + (d - 1 - j)) =
        μ.rowLen j - ν.val.rowLen j := by
      intro j
      rw [he, Fin.val_castSucc]
      have := j.isLt
      have := hle j
      omega
    have hexp : μ.card - ν.val.card = e (Fin.last d) +
        ∑ j : Fin d, (e j.castSucc - 1 - (ν.val.rowLen j + (d - 1 - j))) := by
      rw [sum_congr rfl fun j _ => h1 j,
        Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i - ν.val.rowLen i),
        sum_tsub_distrib _ fun i _ => hle i, YoungAux.card_eq_sum_rowLen μ hμ, sum_range_succ,
        YoungAux.card_eq_sum_rowLen ν.val hν.2, he, Fin.val_last]
      have : ∑ i ∈ range d, ν.val.rowLen i ≤ ∑ i ∈ range d, μ.rowLen i :=
        sum_le_sum fun i _ => hle i
      omega
    rw [hexp, pow_add, prod_pow_eq_pow_sum]
    ring

/-- **Bialternant formula**: `s_μ(x) · det (x_i ^ (d-1-j)) = det (x_i ^ (μ_j + d-1-j))`. -/
theorem schurPoly_mul_vandermonde : ∀ {d : ℕ} (μ : YoungDiagram), μ.colLen 0 ≤ d →
    ∀ x : Fin d → R, schurPoly μ x * (vandermondeRev x).det = (alternantMatrix μ x).det
  | 0, μ, hμ, x => by
    rw [YoungAux.eq_bot_of_colLen_eq_zero (Nat.le_zero.1 hμ), schurPoly_empty,
      Matrix.det_isEmpty, Matrix.det_isEmpty, one_mul]
  | d + 1, μ, hμ, x => by
    set y := x (Fin.last d)
    set x' : Fin d → R := x ∘ Fin.castSucc
    have key : ∀ κ : YoungDiagram, κ.colLen 0 ≤ d + 1 →
        (alternantMatrix κ x).det =
          (∏ i : Fin d, (x i.castSucc - y)) * ((vandermondeRev x').det * schurPoly κ x) := by
      intro κ hκ
      set e : Fin (d + 1) → ℕ := fun j => κ.rowLen j + (d + 1 - 1 - j) with he
      have he' : ∀ j : Fin (d + 1), e j = κ.rowLen j + (d - j) := fun j => by simp [e]
      have hmono : ∀ j : Fin d, e j.succ ≤ e j.castSucc := by
        intro j
        rw [he', he', Fin.val_succ, Fin.val_castSucc]
        have := κ.rowLen_anti j (j + 1) (Nat.le_succ _)
        have := j.isLt
        omega
      have hA : alternantMatrix κ x = Matrix.of fun i j => x i ^ e j := rfl
      rw [hA, det_pow_succ e hmono x,
        sum_piFinset_eq_sum_interlacing κ hκ e he' y
          (fun r => (Matrix.of fun i j => x i.castSucc ^ r j).det)]
      congr 1
      rw [schurPoly_succ_eq_sum_interlacing κ x, mul_sum]
      refine sum_congr rfl fun ν _ => ?_
      split_ifs with hν
      · have ih := schurPoly_mul_vandermonde ν.val hν x'
        change y ^ (κ.card - ν.val.card) * (alternantMatrix ν.val x').det = _
        rw [← ih]
        ring
      · rw [schurPoly_zero_of_lt_colLen (not_le.1 hν), mul_zero, mul_zero]
    have hV := key ⊥ ((YoungAux.rowLen_eq_zero_iff ⊥ (d + 1)).1 (YoungAux.rowLen_bot _))
    rw [alternantMatrix_bot, schurPoly_empty, mul_one] at hV
    rw [key μ hμ, hV]
    ring

end Bialternant

/-! ### The Weyl dimension formula -/

section Weyl

/-- The shifted row lengths `μ_j + (d - 1 - j)` appearing as exponents in the bialternant. -/
@[expose] def shiftedRowLen (μ : YoungDiagram) (d : ℕ) (j : Fin d) : ℕ :=
  μ.rowLen j + (d - 1 - j)

theorem strictAnti_shiftedRowLen (μ : YoungDiagram) (d : ℕ) :
    StrictAnti (shiftedRowLen μ d) := by
  intro i j hij
  have h1 := μ.rowLen_anti i j hij.le
  have h2 := j.isLt
  have h3 : (i : ℕ) < j := hij
  simp only [shiftedRowLen]
  omega

theorem shiftedRowLen_bot (d : ℕ) (j : Fin d) : shiftedRowLen ⊥ d j = d - 1 - j := by
  simp [shiftedRowLen, YoungAux.rowLen_bot]

theorem map_schurPoly {S T : Type*} [CommSemiring S] [CommSemiring T] (f : S →+* T)
    (μ : YoungDiagram) {d : ℕ} (x : Fin d → S) :
    f (schurPoly μ x) = schurPoly μ (fun i => f (x i)) := by
  simp only [schurPoly, map_sum, map_prod]

theorem pow_sub_pow_eq_one_sub_mul {S : Type*} [CommRing S] (z : S) {a b : ℕ} (h : b ≤ a) :
    z ^ b - z ^ a = (1 - z) * (z ^ b * ∑ t ∈ range (a - b), z ^ t) := by
  rw [mul_left_comm, mul_neg_geom_sum, mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h]

theorem det_vandermonde_pow {S : Type*} [CommRing S] {d : ℕ} (z : S) (a : Fin d → ℕ)
    (ha : StrictAnti a) :
    (Matrix.vandermonde fun j => z ^ a j).det =
      (∏ i : Fin d, (1 - z) ^ #(Ioi i)) *
        ∏ i : Fin d, ∏ j ∈ Ioi i, (z ^ a j * ∑ t ∈ range (a i - a j), z ^ t) := by
  rw [Matrix.det_vandermonde, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr rfl fun j hj =>
    pow_sub_pow_eq_one_sub_mul z (ha.antitone (le_of_lt (mem_Ioi.1 hj))),
    prod_mul_distrib, prod_const]

theorem alternantMatrix_pow {S : Type*} [CommRing S] {d : ℕ} (z : S) (μ : YoungDiagram) :
    alternantMatrix μ (fun i : Fin d => z ^ (i : ℕ)) =
      (Matrix.vandermonde fun j => z ^ shiftedRowLen μ d j).transpose := by
  ext i j
  simp only [alternantMatrix, Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
    shiftedRowLen]
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- The Weyl dimension formula, in multiplicative form. -/
theorem schurPoly_ones_mul_prod (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d) :
    schurPoly μ (fun _ : Fin d => (1 : ℝ)) *
        ∏ i : Fin d, ∏ j ∈ Ioi i, ((shiftedRowLen ⊥ d i - shiftedRowLen ⊥ d j : ℕ) : ℝ) =
      ∏ i : Fin d, ∏ j ∈ Ioi i, ((shiftedRowLen μ d i - shiftedRowLen μ d j : ℕ) : ℝ) := by
  have h := schurPoly_mul_vandermonde μ hμ
    (fun i : Fin d => (Polynomial.X : Polynomial ℝ) ^ (i : ℕ))
  rw [← alternantMatrix_bot, alternantMatrix_pow, alternantMatrix_pow, Matrix.det_transpose,
    Matrix.det_transpose, det_vandermonde_pow _ _ (strictAnti_shiftedRowLen ⊥ d),
    det_vandermonde_pow _ _ (strictAnti_shiftedRowLen μ d), mul_left_comm] at h
  have h1X : (1 - Polynomial.X : Polynomial ℝ) ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  have hC : (∏ i : Fin d, (1 - Polynomial.X : Polynomial ℝ) ^ #(Ioi i)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ h1X
  have h2 := congrArg (Polynomial.eval 1) (mul_left_cancel₀ hC h)
  rw [Polynomial.eval_mul, ← Polynomial.coe_evalRingHom, map_schurPoly] at h2
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using h2

theorem prod_Ioi_sub_bot (d : ℕ) :
    ∏ i : Fin d, ∏ j ∈ Ioi i, ((shiftedRowLen ⊥ d i - shiftedRowLen ⊥ d j : ℕ) : ℝ) =
      ∏ i : Fin d, ∏ j ∈ Ioi i, ((j.val - i.val : ℕ) : ℝ) := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
  have h1 : (i : ℕ) < j := Fin.lt_def.1 (mem_Ioi.1 hj)
  have h2 := j.isLt
  rw [shiftedRowLen_bot, shiftedRowLen_bot, show d - 1 - (i : ℕ) - (d - 1 - j) = j - i by omega]

/-- **Weyl dimension formula**: `s_μ(1^d) = ∏_{i<j} (a_i - a_j) / ∏_{i<j} (j - i)`. -/
theorem schurPoly_ones_eq_weyl (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d) :
    schurPoly μ (fun _ : Fin d => (1 : ℝ)) =
      (∏ i : Fin d, ∏ j ∈ Ioi i, ((shiftedRowLen μ d i - shiftedRowLen μ d j : ℕ) : ℝ)) /
        ∏ i : Fin d, ∏ j ∈ Ioi i, ((j.val - i.val : ℕ) : ℝ) := by
  have hD : ∏ i : Fin d, ∏ j ∈ Ioi i, ((j.val - i.val : ℕ) : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => by
      have : (i : ℕ) < j := Fin.lt_def.1 (mem_Ioi.1 hj)
      exact Nat.cast_ne_zero.2 (by omega)
  rw [eq_div_iff hD, ← prod_Ioi_sub_bot, schurPoly_ones_mul_prod μ hμ]

end Weyl

/-! ### Hook lengths and the hook-content formula -/

section HookContent

/-- The hook length of the cell `c = (i, j)` of `μ`: `(μ_i - j) + (μ'_j - i) - 1`. -/
@[expose] def hookLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (μ.rowLen c.1 - c.2) + (μ.colLen c.2 - c.1) - 1

/-- The content `j - i` of the cell `c = (i, j)`. -/
@[expose] def boxContent (c : ℕ × ℕ) : ℤ :=
  (c.2 : ℤ) - (c.1 : ℤ)

theorem hookLength_pos {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    0 < hookLength μ c := by
  rw [YoungDiagram.mem_cells] at hc
  have h1 := μ.mem_iff_lt_rowLen.1 hc
  have h2 := μ.mem_iff_lt_colLen.1 hc
  unfold hookLength
  omega

/-- One row of the Frobenius hook formula: the hook lengths in row `i`, together with the
differences `a_i - a_k` for `k > i`, are exactly `1, …, a_i`. -/
theorem prod_hookLength_row (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d) (i : Fin d) :
    (∏ j ∈ range (μ.rowLen i), hookLength μ (i, j)) *
        ∏ k ∈ Ioi i, (shiftedRowLen μ d i - shiftedRowLen μ d k) =
      (shiftedRowLen μ d i).factorial := by
  classical
  have hi := i.isLt
  have hcol : ∀ j, μ.colLen j ≤ d := fun j => (μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ
  -- facts about a cell `(i, j)` of row `i`
  have hcell : ∀ j ∈ range (μ.rowLen i), j < μ.rowLen i ∧ (i : ℕ) < μ.colLen j := fun j hj => by
    rw [mem_range] at hj
    exact ⟨hj, μ.mem_iff_lt_colLen.1 (μ.mem_iff_lt_rowLen.2 hj)⟩
  have hS : Set.InjOn (fun j => hookLength μ (i, j)) (range (μ.rowLen i)) := by
    intro j1 hj1 j2 hj2 h
    have c1 := hcell j1 hj1
    have c2 := hcell j2 hj2
    simp only [hookLength] at h
    rcases lt_trichotomy j1 j2 with h12 | h12 | h12
    · have := μ.colLen_anti j1 j2 h12.le
      omega
    · exact h12
    · have := μ.colLen_anti j2 j1 h12.le
      omega
  have hT : Set.InjOn (fun k => shiftedRowLen μ d i - shiftedRowLen μ d k) (Ioi i) := by
    intro k1 hk1 k2 hk2 h
    have s1 := (strictAnti_shiftedRowLen μ d) (mem_Ioi.1 hk1)
    have s2 := (strictAnti_shiftedRowLen μ d) (mem_Ioi.1 hk2)
    simp only at h
    rcases lt_trichotomy k1 k2 with h12 | h12 | h12
    · have := (strictAnti_shiftedRowLen μ d) h12
      omega
    · exact h12
    · have := (strictAnti_shiftedRowLen μ d) h12
      omega
  have hdisj : Disjoint ((range (μ.rowLen i)).image fun j => hookLength μ (i, j))
      ((Ioi i).image fun k => shiftedRowLen μ d i - shiftedRowLen μ d k) := by
    rw [disjoint_left]
    intro t ht1 ht2
    obtain ⟨j, hj, rfl⟩ := mem_image.1 ht1
    obtain ⟨k, hk, hjk⟩ := mem_image.1 ht2
    have c := hcell j hj
    have hik : (i : ℕ) < k := Fin.lt_def.1 (mem_Ioi.1 hk)
    have hk2 := k.isLt
    have hrow := μ.rowLen_anti i k hik.le
    simp only [shiftedRowLen, hookLength] at hjk
    by_cases hkj : ((k : ℕ), j) ∈ μ
    · have e1 := μ.mem_iff_lt_rowLen.1 hkj
      have e2 := μ.mem_iff_lt_colLen.1 hkj
      omega
    · rw [μ.mem_iff_lt_rowLen, not_lt] at hkj
      have e2 : μ.colLen j ≤ k := by
        by_contra hc
        exact absurd (μ.mem_iff_lt_rowLen.1 (μ.mem_iff_lt_colLen.2 (not_le.1 hc))) (not_lt.2 hkj)
      omega
  have hsub : ((range (μ.rowLen i)).image fun j => hookLength μ (i, j)) ∪
      ((Ioi i).image fun k => shiftedRowLen μ d i - shiftedRowLen μ d k) ⊆
        Ico 1 (shiftedRowLen μ d i + 1) := by
    intro t ht
    rw [mem_Ico]
    rcases mem_union.1 ht with ht | ht
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 ht
      have c := hcell j hj
      have := hcol j
      simp only [shiftedRowLen, hookLength]
      omega
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
      have := (strictAnti_shiftedRowLen μ d) (mem_Ioi.1 hk)
      omega
  have hcard : #(Ico 1 (shiftedRowLen μ d i + 1)) ≤
      #(((range (μ.rowLen i)).image fun j => hookLength μ (i, j)) ∪
      ((Ioi i).image fun k => shiftedRowLen μ d i - shiftedRowLen μ d k)) := by
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hS, card_image_of_injOn hT, card_range,
      Fin.card_Ioi, Nat.card_Ico]
    simp only [shiftedRowLen]
    omega
  have heq := eq_of_subset_of_card_le hsub hcard
  rw [← prod_Ico_id_eq_factorial, ← heq, prod_union hdisj, prod_image hS, prod_image hT]

/-- **Frobenius hook product**: `∏_{c ∈ μ} h(c) · ∏_{i<j} (a_i - a_j) = ∏_i a_i!`. -/
theorem prod_hookLength_eq (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d) :
    (∏ c ∈ μ.cells, hookLength μ c) *
        ∏ i : Fin d, ∏ j ∈ Ioi i, (shiftedRowLen μ d i - shiftedRowLen μ d j) =
      ∏ i : Fin d, (shiftedRowLen μ d i).factorial := by
  rw [YoungAux.prod_cells μ hμ,
    ← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ range (μ.rowLen i), hookLength μ (i, j)),
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => prod_hookLength_row μ hμ i

theorem prod_range_succ_add_mul_factorial (n m : ℕ) :
    (∏ j ∈ range m, (n + 1 + j)) * n.factorial = (n + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, mul_right_comm, ih, ← Nat.add_assoc, Nat.factorial_succ]
    ring

/-- The contents of row `i` turn `(d - 1 - i)!` into `a_i!`. -/
theorem prod_content_mul_factorial (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d) :
    (∏ c ∈ μ.cells, ((d : ℝ) + (boxContent c : ℝ))) *
        ∏ i : Fin d, ((shiftedRowLen ⊥ d i).factorial : ℝ) =
      ∏ i : Fin d, ((shiftedRowLen μ d i).factorial : ℝ) := by
  rw [YoungAux.prod_cells μ hμ,
    ← Fin.prod_univ_eq_prod_range
      (fun i => ∏ j ∈ range (μ.rowLen i), ((d : ℝ) + (boxContent (i, j) : ℝ))),
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [shiftedRowLen_bot, shiftedRowLen, add_comm (μ.rowLen i),
    ← prod_range_succ_add_mul_factorial (d - 1 - i) (μ.rowLen i)]
  push_cast
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have h : ((d - 1 - (i : ℕ) : ℕ) : ℝ) + 1 + i = d := by
    exact_mod_cast (by omega : d - 1 - (i : ℕ) + 1 + i = d)
  simp only [boxContent]
  push_cast
  linarith

theorem prod_factorial_shiftedRowLen_bot_pos (d : ℕ) :
    0 < ∏ i : Fin d, ((shiftedRowLen ⊥ d i).factorial : ℝ) :=
  prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _)

/-- **Hook-content formula**: `s_μ(1^d) · ∏_{c ∈ μ} h(c) = ∏_{c ∈ μ} (d + c(c))`. -/
theorem schurPoly_ones_eq_hookContent (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d) :
    schurPoly μ (fun _ : Fin d => (1 : ℝ)) * (∏ c ∈ μ.cells, (hookLength μ c : ℝ)) =
      ∏ c ∈ μ.cells, ((d : ℝ) + (boxContent c : ℝ)) := by
  have hW := schurPoly_ones_mul_prod μ hμ
  have hF : ((∏ c ∈ μ.cells, hookLength μ c :) : ℝ) *
      ((∏ i : Fin d, ∏ j ∈ Ioi i, (shiftedRowLen μ d i - shiftedRowLen μ d j) : ℕ) : ℝ) =
      ((∏ i : Fin d, (shiftedRowLen μ d i).factorial : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, prod_hookLength_eq μ hμ]
  have hFb : ((∏ i : Fin d, ∏ j ∈ Ioi i, (shiftedRowLen ⊥ d i - shiftedRowLen ⊥ d j) : ℕ) : ℝ) =
      ((∏ i : Fin d, (shiftedRowLen ⊥ d i).factorial : ℕ) : ℝ) := by
    rw [← prod_hookLength_eq ⊥ ((YoungAux.rowLen_eq_zero_iff ⊥ d).1 (YoungAux.rowLen_bot _)),
      YoungDiagram.cells_bot, prod_empty, one_mul]
  push_cast at hF hFb
  have hC := prod_content_mul_factorial μ hμ
  have hpos := prod_factorial_shiftedRowLen_bot_pos d
  rw [← hFb] at hC hpos
  refine mul_right_cancel₀ hpos.ne' ?_
  rw [hC, ← hF, ← hW]
  ring

/-- The number `f^μ = |μ|! / ∏ h(c)` of standard Young tableaux, via the hook length formula. -/
noncomputable def hookDim (μ : YoungDiagram) : ℝ :=
  (μ.card.factorial : ℝ) / ∏ c ∈ μ.cells, (hookLength μ c : ℝ)

theorem prod_hookLength_pos (μ : YoungDiagram) : 0 < ∏ c ∈ μ.cells, (hookLength μ c : ℝ) :=
  prod_pos fun _ hc => Nat.cast_pos.2 (hookLength_pos hc)

theorem hookDim_pos (μ : YoungDiagram) : 0 < hookDim μ :=
  div_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) (prod_hookLength_pos μ)

theorem colLen_rowDiagram_le (m : ℕ) : (rowDiagram m).colLen 0 ≤ 1 :=
  (YoungAux.rowLen_eq_zero_iff _ _).1 <| Nat.eq_zero_of_not_pos fun h =>
    absurd (mem_rowDiagram.1 ((rowDiagram m).mem_iff_lt_rowLen.2 h)).1 one_ne_zero

theorem prod_cells_rowDiagram {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ × ℕ → M) :
    ∏ c ∈ (rowDiagram m).cells, f c = ∏ j ∈ range m, f (0, j) := by
  rw [YoungAux.prod_cells _ (colLen_rowDiagram_le m), prod_range_one, rowLen_rowDiagram_zero]

theorem hookLength_rowDiagram {m j : ℕ} (hj : j < m) :
    hookLength (rowDiagram m) (0, j) = m - j := by
  have h0 : (0, j) ∈ rowDiagram m := mem_rowDiagram.2 ⟨rfl, hj⟩
  have h1 : (1, j) ∉ rowDiagram m := fun h => one_ne_zero (mem_rowDiagram.1 h).1
  rw [(rowDiagram m).mem_iff_lt_colLen] at h0 h1
  simp only [hookLength, rowLen_rowDiagram_zero]
  omega

/-- `m! · s_(m)(1^d) = d (d + 1) ⋯ (d + m - 1)`, from the hook-content formula. -/
theorem factorial_mul_schurPoly_rowDiagram_ones {d : ℕ} (m : ℕ) (hd : 0 < d) :
    (m.factorial : ℝ) * schurPoly (rowDiagram m) (fun _ : Fin d => (1 : ℝ)) =
      ∏ j ∈ range m, ((d : ℝ) + j) := by
  have h := schurPoly_ones_eq_hookContent (rowDiagram m) ((colLen_rowDiagram_le m).trans hd)
  rw [prod_cells_rowDiagram, prod_cells_rowDiagram] at h
  have hprod : ∏ j ∈ range m, (hookLength (rowDiagram m) (0, j) : ℝ) = (m.factorial : ℝ) := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
      ← prod_range_reflect (fun j => ((j + 1 : ℕ) : ℝ)) m]
    refine prod_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [hookLength_rowDiagram hj]
    congr 1
    omega
  rw [hprod, mul_comm] at h
  rw [h]
  refine prod_congr rfl fun j _ => ?_
  simp [boxContent]

/-- **The constant `K_d(μ) ≤ 1`** in `paper/paper.tex`:
`|μ|! s_μ(1^d) / (f^μ ∏_i μ_i! h_{μ_i}(1^d)) = ∏_{(i,j) ∈ μ} (d + j - i) / (d + j) ≤ 1`. -/
theorem factorial_mul_schurPoly_div_le_one (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d) :
    (μ.card.factorial : ℝ) * schurPoly μ (fun _ : Fin d => (1 : ℝ)) /
        (hookDim μ * ∏ i ∈ range (μ.colLen 0), ((μ.rowLen i).factorial : ℝ) *
          schurPoly (rowDiagram (μ.rowLen i)) (fun _ : Fin d => (1 : ℝ))) ≤ 1 := by
  have hHC := schurPoly_ones_eq_hookContent μ hμ
  have hH := prod_hookLength_pos μ
  have hnum : (μ.card.factorial : ℝ) * schurPoly μ (fun _ : Fin d => (1 : ℝ)) =
      hookDim μ * ∏ c ∈ μ.cells, ((d : ℝ) + (boxContent c : ℝ)) := by
    rw [← hHC, hookDim]
    field_simp
  have hden : ∏ i ∈ range (μ.colLen 0), ((μ.rowLen i).factorial : ℝ) *
      schurPoly (rowDiagram (μ.rowLen i)) (fun _ : Fin d => (1 : ℝ)) =
      ∏ c ∈ μ.cells, ((d : ℝ) + c.2) := by
    rw [YoungAux.prod_cells μ le_rfl]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    exact factorial_mul_schurPoly_rowDiagram_ones _ (by omega)
  have hcell : ∀ c ∈ μ.cells, (c.1 : ℝ) < d := fun c hc => by
    rw [YoungDiagram.mem_cells] at hc
    have h1 := μ.mem_iff_lt_colLen.1 hc
    have h2 := μ.colLen_anti 0 c.2 (Nat.zero_le _)
    exact_mod_cast (by omega : c.1 < d)
  have hQ : 0 < ∏ c ∈ μ.cells, ((d : ℝ) + c.2) := prod_pos fun c hc => by
    have := hcell c hc
    have : (0 : ℝ) ≤ c.1 := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ c.2 := Nat.cast_nonneg _
    linarith
  rw [hnum, hden, mul_div_mul_left _ _ (hookDim_pos μ).ne', div_le_one hQ]
  refine prod_le_prod₀ (fun c hc => ?_) (fun c _ => ?_)
  · have := hcell c hc
    have : (0 : ℝ) ≤ c.2 := Nat.cast_nonneg _
    simp only [boxContent]
    push_cast
    linarith
  · simp only [boxContent]
    push_cast
    have : (0 : ℝ) ≤ c.1 := Nat.cast_nonneg _
    linarith

end HookContent

end Lieb
