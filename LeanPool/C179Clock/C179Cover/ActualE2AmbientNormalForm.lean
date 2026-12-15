/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE2DistinctAxisAssignment
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual E2 Ambient Normal Form. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups
noncomputable section

theorem c179_E2_null_outer_literal (x y : Fin 2 → ℝ) :
    c179E2NullVectorInput x y = Matrix.vecMulVec (Fin.cons 1 x) (Fin.cons 1 y) := by
  have hTwo (f : Fin 2 → ℝ) : (Fin.cons 1 f : Fin 3 → ℝ) (2 : Fin 3) = f 1 := rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179E2NullVectorInput,c179E2NullInput,Matrix.vecMulVec_apply,Matrix.vecHead,
      Matrix.vecTail,Function.comp_apply,hTwo]

private def c179E2SpanPlus : Fin 2 → ℝ := ![1,0]
private def c179E2SpanMinus : Fin 2 → ℝ := ![-1,0]
private def c179E2SpanSecond : Fin 2 → ℝ := ![0,1]

private theorem c179_E2_span_plus_unit : c179E2SpatialNormSq c179E2SpanPlus = 1 := by
  norm_num [c179E2SpatialNormSq,c179E2SpanPlus]
private theorem c179_E2_span_minus_unit : c179E2SpatialNormSq c179E2SpanMinus = 1 := by
  norm_num [c179E2SpatialNormSq,c179E2SpanMinus]
private theorem c179_E2_span_second_unit : c179E2SpatialNormSq c179E2SpanSecond = 1 := by
  norm_num [c179E2SpatialNormSq,c179E2SpanSecond]

private theorem c179_E2_span_three_lifts (v : CoverVector) :
    v = ((v 0 - v 2 + v 1)/2) • Fin.cons 1 c179E2SpanPlus +
      ((v 0 - v 2 - v 1)/2) • Fin.cons 1 c179E2SpanMinus +
      (v 2) • Fin.cons 1 c179E2SpanSecond := by
  funext i
  fin_cases i <;>
    norm_num [c179E2SpanPlus,c179E2SpanMinus,c179E2SpanSecond,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] <;> ring

/-- Equality on exact original unit-pair tensors determines the ambient linear map. -/
theorem c179_E2_linear_eq_on_original_null_span (L K : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h : ∀ x y : Fin 2 → ℝ, c179E2SpatialNormSq x = 1 → c179E2SpatialNormSq y = 1 →
      L (c179E2NullVectorInput x y) = K (c179E2NullVectorInput x y)) :
    L = K := by
  have hUnit (x y : Fin 2 → ℝ) (hx : c179E2SpatialNormSq x = 1)
      (hy : c179E2SpatialNormSq y = 1) :
      L (Matrix.vecMulVec (Fin.cons 1 x) (Fin.cons 1 y)) =
        K (Matrix.vecMulVec (Fin.cons 1 x) (Fin.cons 1 y)) := by
    simpa only [c179_E2_null_outer_literal] using h x y hx hy
  have hLeft (u : CoverVector) (y : Fin 2 → ℝ) (hy : c179E2SpatialNormSq y = 1) :
      L (Matrix.vecMulVec u (Fin.cons 1 y)) = K (Matrix.vecMulVec u (Fin.cons 1 y)) := by
    rw [c179_E2_span_three_lifts u]
    simp only [Matrix.add_vecMulVec,Matrix.smul_vecMulVec,map_add,map_smul,
      hUnit c179E2SpanPlus y c179_E2_span_plus_unit hy,
      hUnit c179E2SpanMinus y c179_E2_span_minus_unit hy,
      hUnit c179E2SpanSecond y c179_E2_span_second_unit hy]
  have hOuter (u v : CoverVector) : L (Matrix.vecMulVec u v) = K (Matrix.vecMulVec u v) := by
    rw [c179_E2_span_three_lifts v]
    simp only [Matrix.vecMulVec_add,Matrix.vecMulVec_smul,map_add,map_smul,
      hLeft u c179E2SpanPlus c179_E2_span_plus_unit,
      hLeft u c179E2SpanMinus c179_E2_span_minus_unit,
      hLeft u c179E2SpanSecond c179_E2_span_second_unit]
  apply LinearMap.ext
  intro M
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add P Q hP hQ => simp only [map_add,hP,hQ]
  | h_std_basis i j a =>
      have hx : (Matrix.single i j a : CoverMatrix) =
          a • (Matrix.single i j (1 : ℝ) : CoverMatrix) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [hx,map_smul,map_smul,Matrix.single_eq_single_vecMulVec_single,hOuter]

/-- The exact block diag(1,A), retaining both real orientation signs of A. -/
def c179E2TimeBlock (A : Matrix (Fin 2) (Fin 2) ℝ) : CoverMatrix :=
  !![1,0,0; 0,A 0 0,A 0 1; 0,A 1 0,A 1 1]

theorem c179_E2_time_block_on_lift (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    (c179E2TimeBlock A).mulVec (Fin.cons 1 x) = Fin.cons 1 (A.mulVec x) := by
  have hTwo (f : Fin 2 → ℝ) : (Fin.cons 1 f : Fin 3 → ℝ) (2 : Fin 3) = f 1 := rfl
  funext i
  fin_cases i <;>
    norm_num [c179E2TimeBlock,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_three,Fin.sum_univ_two,
      Matrix.vecHead,Matrix.vecTail,Function.comp_apply,hTwo]

theorem c179_E2_time_block_on_null (A B : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ) :
    c179E2TimeBlock A * c179E2NullVectorInput x y * (c179E2TimeBlock B)ᵀ =
      c179E2NullVectorInput (A.mulVec x) (B.mulVec y) := by
  simp only [c179_E2_null_outer_literal,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose,c179_E2_time_block_on_lift]
  rw [c179_E2_time_block_on_lift B y]

private theorem c179_E2_null_swap (x y : Fin 2 → ℝ) :
    (c179E2NullVectorInput x y)ᵀ = c179E2NullVectorInput y x := by
  simp only [c179_E2_null_outer_literal,Matrix.transpose_vecMulVec]

private def c179E2BlockComparison (A B : Matrix (Fin 2) (Fin 2) ℝ) (swap : Bool) :
    CoverMatrix →ₗ[ℝ] CoverMatrix :=
  let K := (LinearMap.mulRight ℝ (c179E2TimeBlock B)ᵀ).comp
    (LinearMap.mulLeft ℝ (c179E2TimeBlock A))
  if swap then K.comp (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap else K

private theorem c179_E2_block_comparison_apply (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (swap : Bool) (X : CoverMatrix) :
    c179E2BlockComparison A B swap X =
      c179E2TimeBlock A * (if swap then Xᵀ else X) * (c179E2TimeBlock B)ᵀ := by
  cases swap <;> rfl

private theorem c179_E2_null_rank_one_from_axes (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (x y a b : Fin 2 → ℝ) (hx : c179E2SpatialNormSq x = 1) (hy : c179E2SpatialNormSq y = 1)
    (ha : ∀ i : Fin 2, (L (c179E2NullVectorInput x y)) i.succ 0 = a i)
    (hb : ∀ j : Fin 2, (L (c179E2NullVectorInput x y)) 0 j.succ = b j) :
    L (c179E2NullVectorInput x y) = c179E2NullVectorInput a b := by
  let M := L (c179E2NullVectorInput x y)
  have h := c179_E2_native_null_image_rank_one L h00 hLorentz (x 0) (x 1) (y 0) (y 1) hx hy
  have hC : M.col 0 = Fin.cons 1 a := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.1
    · exact ha j
  have hR : M 0 = Fin.cons 1 b := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.1
    · exact hb j
  rw [c179_E2_null_outer_literal a b]
  apply Matrix.ext
  intro i j
  change M i j = (Fin.cons 1 a : Fin 3 → ℝ) i * (Fin.cons 1 b : Fin 3 → ℝ) j
  rw [← hC,← hR]
  exact h.2 i j

private theorem c179_E2_normal_form_from_axes (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (swap : Bool)
    (hRead : ∀ x y : Fin 2 → ℝ, c179E2SpatialNormSq x = 1 → c179E2SpatialNormSq y = 1 →
      (∀ i : Fin 2, (L (c179E2NullVectorInput x y)) i.succ 0 =
        (A.mulVec (if swap then y else x)) i) ∧
      (∀ j : Fin 2, (L (c179E2NullVectorInput x y)) 0 j.succ =
        (B.mulVec (if swap then x else y)) j)) :
    ∀ X : CoverMatrix, L X = c179E2TimeBlock A *
      (if swap then Xᵀ else X) * (c179E2TimeBlock B)ᵀ := by
  have hL : L = c179E2BlockComparison A B swap := by
    apply c179_E2_linear_eq_on_original_null_span
    intro x y hx hy
    have h := hRead x y hx hy
    have hn := c179_E2_null_rank_one_from_axes L h00 hLorentz x y
      (A.mulVec (if swap then y else x)) (B.mulVec (if swap then x else y)) hx hy h.1 h.2
    rw [hn,c179_E2_block_comparison_apply]
    cases swap
    · change c179E2NullVectorInput (A.mulVec x) (B.mulVec y) =
        c179E2TimeBlock A * c179E2NullVectorInput x y * (c179E2TimeBlock B)ᵀ
      exact (c179_E2_time_block_on_null A B x y).symm
    · change c179E2NullVectorInput (A.mulVec y) (B.mulVec x) =
        c179E2TimeBlock A * (c179E2NullVectorInput x y)ᵀ * (c179E2TimeBlock B)ᵀ
      rw [c179_E2_null_swap,c179_E2_time_block_on_null]
  intro X
  exact (congrArg (fun V : CoverMatrix →ₗ[ℝ] CoverMatrix => V X) hL).trans
    (c179_E2_block_comparison_apply A B swap X)

theorem c179_E2_original_ambient_normal_form (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ*A=1 ∧ Bᵀ*B=1 ∧
      ((∀ X : CoverMatrix, L X = c179E2TimeBlock A * X * (c179E2TimeBlock B)ᵀ) ∨
       (∀ X : CoverMatrix, L X = c179E2TimeBlock A * Xᵀ * (c179E2TimeBlock B)ᵀ)) := by
  let Xc := c179E2XSpatialCoefficients L false
  let Yc := c179E2YSpatialCoefficients L false
  let Xr := c179E2XSpatialCoefficients L true
  let Yr := c179E2YSpatialCoefficients L true
  have hDir : (Xcᵀ*Xc=1 ∧ Yc=0 ∧ Xr=0 ∧ Yrᵀ*Yr=1) ∨
      (Xc=0 ∧ Ycᵀ*Yc=1 ∧ Xrᵀ*Xr=1 ∧ Yr=0) :=
    c179_E2_original_axes_use_distinct_inputs L h00 hLorentz
  rcases hDir with ⟨hA,hY,hX,hB⟩ | ⟨hX,hA,hB,hY⟩
  · refine ⟨Xc,Yr,hA,hB,Or.inl ?_⟩
    refine c179_E2_normal_form_from_axes L h00 hLorentz Xc Yr false ?_
    intro x y hx hy
    constructor
    · intro i
      have hh : (L (c179E2NullVectorInput x y)) i.succ 0 =
          (Xc.mulVec x + Yc.mulVec y) i :=
        c179_E2_original_null_axis_read L h00 hLorentz x y hx hy false i
      change (L (c179E2NullVectorInput x y)) i.succ 0 = (Xc.mulVec x) i
      simpa only [hY,Matrix.zero_mulVec,add_zero] using hh
    · intro j
      have hh : (L (c179E2NullVectorInput x y)) 0 j.succ =
          (Xr.mulVec x + Yr.mulVec y) j :=
        c179_E2_original_null_axis_read L h00 hLorentz x y hx hy true j
      change (L (c179E2NullVectorInput x y)) 0 j.succ = (Yr.mulVec y) j
      simpa only [hX,Matrix.zero_mulVec,zero_add] using hh
  · refine ⟨Yc,Xr,hA,hB,Or.inr ?_⟩
    refine c179_E2_normal_form_from_axes L h00 hLorentz Yc Xr true ?_
    intro x y hx hy
    constructor
    · intro i
      have hh : (L (c179E2NullVectorInput x y)) i.succ 0 =
          (Xc.mulVec x + Yc.mulVec y) i :=
        c179_E2_original_null_axis_read L h00 hLorentz x y hx hy false i
      change (L (c179E2NullVectorInput x y)) i.succ 0 = (Yc.mulVec y) i
      simpa only [hX,Matrix.zero_mulVec,zero_add] using hh
    · intro j
      have hh : (L (c179E2NullVectorInput x y)) 0 j.succ =
          (Xr.mulVec x + Yr.mulVec y) j :=
        c179_E2_original_null_axis_read L h00 hLorentz x y hx hy true j
      change (L (c179E2NullVectorInput x y)) 0 j.succ = (Xr.mulVec x) j
      simpa only [hY,Matrix.zero_mulVec,add_zero] using hh

end
end C179Cover
