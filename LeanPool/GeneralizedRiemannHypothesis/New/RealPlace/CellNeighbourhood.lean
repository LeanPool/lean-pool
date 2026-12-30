/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Bessel.BesselNormInvariance
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.GramSection

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Jacobian and injectivity of the open-cell double coset chart of U(p,q). Explicit
perturbation bounds for determinant, inverse and discriminant near an open-cell matrix. -/

@[expose] public section

namespace GRH

open Fin Module Complex Finset HasGaussianIntegral Haar MatMul Matrix MeasureTheory Sum
  Norms.L2Operator

/-- The chart (Z, η, q, y, q') ↦ u(q)·c(η)·γ_Z·(u(q')·c(y))⁻¹ of G₁, with u = `unipotentOf` and
c the Cayley chart of H = U(X₀), at η after the coordinate change `skewColumnEquiv`. -/
noncomputable def openCellChart {𝔰 : Shape} := fun (Z, θ, q, η, r) ↦ unipotentOf q * embedH
    (cayleyChart 1 (skewColumnEquiv 𝔰.k₀ (θ, 0))) * gramSection Z *
  (unipotentOf r * embedH (cayleyChart 1 η))⁻¹


attribute [-simp] Prod.forall map_mul _root_.mul_inv_rev

attribute [local simp] forall_fin_succ' coe_embedH inclMatrix_gram_eq_zero
  inclMatrix_gram_mul_eq_zero inclMatrix_gram_eq_one inclMatrix_gram_mul_eq_self actOnCols
  sectionFrame sectionMatrix val_unipotentOf_coe

private noncomputable abbrev chartDefiniteIndex (𝔰 : Shape) (j : 𝔰.κ) : 𝔰.BesselIndex :=
  .inr (.inl (if j = 𝔰.k₀ then .inr () else .inl j))

private lemma chartDefiniteIndex_at_base (𝔰 : Shape) :
    chartDefiniteIndex 𝔰 𝔰.k₀ = 𝔰.z := by simp [chartDefiniteIndex, Shape.z]

/-- The real-linear map from square matrices S to the parameter space of the chart
`openCellChart` that reads each parameter from a block of S; its Z-component is F'ᴴSF,
with F = `Shape.frameCols` and F' = `Shape.dualFrameCols`. -/
noncomputable def chartCoords {𝔰 : Shape} := let r i := inr (inl (ite (i = 𝔰.k₀) (inr ()) (inl i)))
  let R S w d := ((skewCoords S).submatrix w w, S.submatrix d w, (skewCoords S).submatrix d d)
  (⟨⟨fun S ↦ (𝔰.dualFrameColsᴴ * S * 𝔰.frameCols, ((skewColumnEquiv 𝔰.k₀).symm (R S r inl).1).1,
    (R S r inl).2, -R S 𝔰.indexX₀ eStar), by simp [R, submatrix_add, ↓neg_add,
         -skewColumnEquiv_spec]⟩, by simp [R, submatrix_smul, -skewColumnEquiv_spec]⟩ : _ →ₗ[ℝ] _)

/-- The real-linear map (η, b, c) ↦ (Wη + Db)Wᴴ + (D·sk(c) − Wbᴴ)Dᴴ, where W, D have columns
x_i, e*_a and sk is `skewOfReal`. -/
noncomputable def besselTangent {𝔰 : Shape} :=
    (.mk ⟨⟨fun (η, b, c) ↦ (𝔰.definiteCols * η + 𝔰.dualCols * b) * 𝔰.definiteColsᴴ +
  (𝔰.dualCols * skewOfReal c - 𝔰.definiteCols * bᴴ) * 𝔰.dualColsᴴ, by
    simp; grind⟩, by simp [star_trivial, smul_sub]⟩ : Matrix 𝔰.κ _ ℂ × 𝔰.UnipotentParams →L[ℝ] _)

lemma logDerivU_unipotentOf_mul_embedH {𝔰 : Shape} {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {z' : V →L[ℝ] _ × 𝔰.UnipotentParams} {z p} (hz : HasFDerivAt z z'
  p) : let F p := unipotentOf (z p).2 * embedH (cayleyChart 1 (z p).1); DifferentiableAtU F p ∧ ∀ v,
    let (η, b, c) := z' v; logDerivU F p v = besselTangent (logDerivU (cayleyChart 1) (z p).1 η,
      b * (cayleyChart 1 (z p).1).val.val,
      c + skewCoords (skewAdjointPart ℝ ((z p).2.1 * bᴴ))) := by
  have h := (besselTangent ∘L .inr ..).hasFDerivAt.comp p hz.snd |>.const_mul 𝔰.J₁
  refine (fun h ↦ ⟨⟨_, h⟩, (congr(_ * $h.fderiv ·).trans ?_)⟩) ((((h.add ((h.mul'
    h).const_smul (2⁻¹ : ℂ))).const_add 1).mul' (((besselTangent ∘L .inl ..).hasFDerivAt.comp p
    (((abs_det_logDerivU_cayleyChart (det_cayleyDenom_one_ne_zero _)).1.hasFDerivAt.comp p
    hz.fst).sub_const 1)).const_add 1)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ ?_)) <;> simp [besselTangent, -map_sub, star, J₁_eq, logDerivU] <;> module

private lemma sum_dual_frame {𝔰 : Shape} (f : 𝔰.BesselIndex → ℝ) :
    (∑ i : Fin (𝔰.ϱ + 1), f (@Fin.snoc 𝔰.ϱ (fun _ ↦ 𝔰.BesselIndex) eStar (𝔰.indexX₀ 𝔰.k₀) i)) =
      (∑ i : Fin 𝔰.ϱ, f (eStar i)) + f (𝔰.indexX₀ 𝔰.k₀) := by
  rw [Fin.sum_univ_castSucc]
  simp

private lemma sum_bessel_frame {𝔰 : Shape} (f : 𝔰.BesselIndex → ℝ) :
    (∑ i : Fin (𝔰.ϱ + 1), f (𝔰.besselFrame i)) =
      (∑ i : Fin 𝔰.ϱ, f (.inl i)) + f 𝔰.z := by
  rw [Fin.sum_univ_castSucc]
  simp [Shape.besselFrame]

private lemma dual_frame_ne_bessel_frame {𝔰 : Shape} (i j : Fin (𝔰.ϱ + 1)) :
    @Fin.snoc 𝔰.ϱ (fun _ ↦ 𝔰.BesselIndex) eStar (𝔰.indexX₀ 𝔰.k₀) i ≠ 𝔰.besselFrame j := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j <;>
    simp [Shape.besselFrame, Shape.indexX₀, Shape.z, eStar]

private noncomputable def frameChange (𝔰 : Shape) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  1 + 𝔰.dualFrameCols * (𝔰.frameCols - 𝔰.dualFrameCols)ᴴ

private lemma frameChange_z {𝔰 : Shape} (i : 𝔰.BesselIndex) :
    frameChange 𝔰 i 𝔰.z = (if i = 𝔰.z then 1 else 0) +
      (if i = 𝔰.indexX₀ 𝔰.k₀ then 1 else 0) := by
  unfold frameChange
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [Shape.dualFrameCols, Shape.frameCols, Shape.besselFrame, Shape.indexX₀, Shape.z, eStar,
    inclMatrix, Matrix.one_apply, Matrix.submatrix_apply, conjTranspose_apply]

private lemma frameChange_indexX₀ {𝔰 : Shape} (j : 𝔰.κ) (hj : j ≠ 𝔰.k₀) (i : 𝔰.BesselIndex) :
    frameChange 𝔰 i (𝔰.indexX₀ j) = if i = 𝔰.indexX₀ j then 1 else 0 := by
  unfold frameChange
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [Shape.dualFrameCols, Shape.frameCols, Shape.besselFrame, Shape.indexX₀, Shape.z, eStar,
    inclMatrix, Matrix.one_apply, Matrix.submatrix_apply, conjTranspose_apply, hj]

private lemma besselTangent_z {𝔰 : Shape}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) (i : 𝔰.BesselIndex) :
    besselTangent v 𝔰.z i = 0 ∧ besselTangent v i 𝔰.z = 0 := by
  simp [besselTangent, inclMatrix, Matrix.mul_apply, Matrix.one_apply,
    Shape.indexX₀, Shape.z, eStar]

private lemma frameChange_inl {𝔰 : Shape} (j : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    frameChange 𝔰 i (.inl j) =
      (if i = .inl j then 1 else 0) + (if i = eStar j then 1 else 0) := by
  unfold frameChange
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [Shape.dualFrameCols, Shape.frameCols, Shape.besselFrame, Shape.indexX₀, Shape.z, eStar,
    inclMatrix, Matrix.one_apply, Matrix.submatrix_apply, conjTranspose_apply]

private lemma frameChange_definite {𝔰 : Shape} (j : 𝔰.κ) (i : 𝔰.BesselIndex) :
    frameChange 𝔰 i (chartDefiniteIndex 𝔰 j) =
      (if i = 𝔰.indexX₀ j then 1 else 0) + (if i = 𝔰.z then if j = 𝔰.k₀ then 1 else 0 else 0) := by
  by_cases same : j = 𝔰.k₀
  · subst j
    rw [chartDefiniteIndex_at_base, frameChange_z]
    simp only [ite_true, add_comm]
  · simpa only [chartDefiniteIndex, ite_eq_right same, ite_self, add_zero, Shape.indexX₀] using
      frameChange_indexX₀ j same i

private lemma besselTangent_inl {𝔰 : Shape}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) (i : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) :
    besselTangent v (.inl i) j = 0 ∧ besselTangent v j (.inl i) = 0 := by
  simp [besselTangent, inclMatrix, Matrix.mul_apply, Matrix.one_apply, Shape.indexX₀, eStar]

private lemma conjugated_entry_of_columns {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [StarRing R] (B C : Matrix I I R) (i j a b c d : I) (x y : R)
    (left : ∀ l, C l i = (if l = a then 1 else 0) + (if l = c then x else 0))
    (right : ∀ l, C l j = (if l = b then 1 else 0) + (if l = d then y else 0))
    (zero_row : ∀ l, B c l = 0) (zero_col : ∀ l, B l d = 0) :
    (Cᴴ * (B * C)) i j = B a b := by
  simp only [Matrix.mul_apply, conjTranspose_apply, left, right, star_add, apply_ite star,
    star_one, star_zero, mul_add, add_mul, mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true, zero_row, zero_col,
    add_zero]

private lemma frameChange_tangent_blocks {𝔰 : Shape}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) :
    let B := besselTangent v
    let C := frameChange 𝔰
    (∀ i j : Fin 𝔰.ϱ, (Cᴴ * (B * C)) (.inl i) (.inl j) = B (eStar i) (eStar j)) ∧
    (∀ (i : Fin 𝔰.ϱ) (j : 𝔰.κ), (Cᴴ * (B * C)) (.inl i) (chartDefiniteIndex 𝔰 j) =
      B (eStar i) (𝔰.indexX₀ j)) ∧
    ∀ i j : 𝔰.κ, (Cᴴ * (B * C)) (chartDefiniteIndex 𝔰 i) (chartDefiniteIndex 𝔰 j) =
      B (𝔰.indexX₀ i) (𝔰.indexX₀ j) := by
  intro B C
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact conjugated_entry_of_columns B C _ _ _ _ _ _ 1 1
      (fun l ↦ by simpa only [add_comm] using frameChange_inl i l)
      (fun l ↦ by simpa only [add_comm] using frameChange_inl j l)
      (fun l ↦ (besselTangent_inl v i l).1) (fun l ↦ (besselTangent_inl v j l).2)
  · exact conjugated_entry_of_columns B C _ _ _ _ _ _ 1 _
      (fun l ↦ by simpa only [add_comm] using frameChange_inl i l) (frameChange_definite j)
      (fun l ↦ (besselTangent_inl v i l).1) (fun l ↦ (besselTangent_z v l).2)
  · exact conjugated_entry_of_columns B C _ _ _ _ _ _ _ _ (frameChange_definite i)
      (frameChange_definite j) (fun l ↦ (besselTangent_z v l).1) (fun l ↦ (besselTangent_z v l).2)

private lemma besselTangent_cross_block {𝔰 : Shape}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) :
    (besselTangent v).submatrix eStar 𝔰.indexX₀ = v.2.1 := by
  apply Matrix.ext
  intro i j
  simp [besselTangent, inclMatrix, Matrix.mul_apply, Matrix.one_apply, Shape.indexX₀, eStar]

private lemma besselTangent_dual_block {𝔰 : Shape}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) (i j : Fin 𝔰.ϱ) :
    besselTangent v (eStar i) (eStar j) = skewOfReal v.2.2 i j := by
  simp [besselTangent, inclMatrix, Matrix.mul_apply, Matrix.one_apply, Shape.indexX₀, eStar]

private lemma besselTangent_definite_block {𝔰 : Shape}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) (i j : 𝔰.κ) :
    besselTangent v (𝔰.indexX₀ i) (𝔰.indexX₀ j) = v.1 i j := by
  simp [besselTangent, inclMatrix, Matrix.mul_apply, Matrix.one_apply, Shape.indexX₀, eStar]

private lemma chartDefiniteIndex_injective {𝔰 : Shape} :
    Function.Injective (chartDefiniteIndex 𝔰) := by
  intro i j h
  by_cases hi : i = 𝔰.k₀ <;> by_cases hj : j = 𝔰.k₀
  · exact hi.trans hj.symm
  · simp [chartDefiniteIndex, hi, hj] at h
  · simp [chartDefiniteIndex, hi, hj] at h
  · simpa [chartDefiniteIndex, hi, hj] using h

private lemma skewCoords_submatrix {I J : Type*} (M : Matrix I I ℂ)
    (r : J → I) (hr : Function.Injective r) :
    (skewCoords M).submatrix r r = skewCoords (M.submatrix r r) := by
  apply Matrix.ext
  intro i j
  simp [skewCoords, hr.eq_iff]

private lemma transport_tangent_blocks {𝔰 : Shape} (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) :
    let C := frameChange 𝔰
    let acted := Cᴴ * (besselTangent v * C)
    (skewCoords acted).submatrix Sum.inl Sum.inl = v.2.2 ∧
      acted.submatrix Sum.inl (chartDefiniteIndex 𝔰) = v.2.1 ∧
      (skewCoords acted).submatrix (chartDefiniteIndex 𝔰) (chartDefiniteIndex 𝔰) =
        skewCoords v.1 := by
  intro C acted
  obtain ⟨iso, cross, definite⟩ := frameChange_tangent_blocks v
  have iso_block : acted.submatrix Sum.inl Sum.inl = skewOfReal v.2.2 :=
    Matrix.ext fun i j ↦ (iso i j).trans (besselTangent_dual_block v i j)
  have definite_block : acted.submatrix (chartDefiniteIndex 𝔰) (chartDefiniteIndex 𝔰) = v.1 :=
    Matrix.ext fun i j ↦ (definite i j).trans (besselTangent_definite_block v i j)
  refine ⟨?_, ?_, ?_⟩
  · rw [skewCoords_submatrix _ _ Sum.inl_injective, iso_block, skewCoords_skewOfReal]
  · exact (Matrix.ext cross).trans (besselTangent_cross_block v)
  · rw [skewCoords_submatrix _ _ chartDefiniteIndex_injective, definite_block]

private lemma besselTangent_submatrix_inl {𝔰 : Shape} {I : Type}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) (r : I → 𝔰.BesselIndex) :
    (besselTangent v).submatrix Sum.inl r = 0 := by
  apply Matrix.ext
  intro i j
  exact (besselTangent_inl v i (r j)).1

private lemma skewCoords_besselTangent_inl {𝔰 : Shape}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) :
    (skewCoords (besselTangent v)).submatrix Sum.inl Sum.inl = 0 := by
  rw [skewCoords_submatrix _ _ Sum.inl_injective, besselTangent_submatrix_inl, map_zero]

private lemma skewCoords_besselTangent_z {𝔰 : Shape}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) (i : 𝔰.BesselIndex) :
    skewCoords (besselTangent v) 𝔰.z i = 0 ∧ skewCoords (besselTangent v) i 𝔰.z = 0 := by
  simp [skewCoords, (besselTangent_z v i).1, (besselTangent_z v i).2]

private lemma transport_tangent_column_coordinates {𝔰 : Shape}
    (left right : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) :
    let r := chartDefiniteIndex 𝔰
    let C := frameChange 𝔰
    let Q := skewCoords (Cᴴ * (besselTangent left * C))
    let B := skewCoords (besselTangent right)
    Q 𝔰.z 𝔰.z - B 𝔰.z 𝔰.z = skewCoords left.1 𝔰.k₀ 𝔰.k₀ ∧
    (fun x : {i : 𝔰.κ // i ≠ 𝔰.k₀} ↦ skewOfReal (Q.submatrix r r) x.val 𝔰.k₀) -
      (fun x ↦ skewOfReal (B.submatrix r r) x.val 𝔰.k₀) =
      fun x ↦ skewOfReal (skewCoords left.1) x.val 𝔰.k₀ := by
  intro r C Q B
  have equation := (transport_tangent_blocks left).2.2
  change Q.submatrix r r = skewCoords left.1 at equation
  constructor
  · have diag := congrArg (fun M : Matrix 𝔰.κ 𝔰.κ ℝ ↦ M 𝔰.k₀ 𝔰.k₀) equation
    simp only [Matrix.submatrix_apply, r, chartDefiniteIndex_at_base] at diag
    have zero : B 𝔰.z 𝔰.z = 0 := (skewCoords_besselTangent_z right 𝔰.z).1
    rw [diag, zero, sub_zero]
  · rw [equation]
    funext x
    have row_zero : B 𝔰.z (r x.val) = 0 := (skewCoords_besselTangent_z right _).1
    have col_zero : B (r x.val) 𝔰.z = 0 := (skewCoords_besselTangent_z right _).2
    simp [skewOfReal, r, chartDefiniteIndex_at_base, row_zero, col_zero]

lemma exists_symm_eq_chartCoords_skewOfReal {𝔰} : ∃ e : _ ≃ₗ[ℝ] _, MeasurePreserving e ∧ ⇑e.symm =
  @chartCoords 𝔰 ∘ₗ skewOfReal := by
  let I := {i : 𝔰.κ // i ≠ 𝔰.k₀}
  let A := Fin (𝔰.ϱ + 1)
  let B := Fin 𝔰.ϱ
  let Pair := Matrix B 𝔰.κ ℂ × Matrix B B ℝ
  let Lower := Matrix 𝔰.κ 𝔰.κ ℝ × Pair
  let Unipotents := Pair × Lower
  let Middle := (ℝ × (I → ℂ)) × Unipotents
  let V := Matrix A A ℂ × Middle
  let columnForm (x : ℝ × (I → ℂ)) := x.1 ^ 2 + ∑ i, ‖x.2 i‖ ^ 2
  let _ : (volume : Measure (ℝ × (I → ℂ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let _ : BorelSpace (ℝ × (I → ℂ)) := Prod.borelSpace
  let _ : HasGaussianIntegral (V := I → ℂ) (1 * Fintype.card I) (fun x ↦ ∑ i, ‖x i‖ ^ 2) :=
    HasGaussianIntegral.pi (V := ℂ) (q := fun x ↦ ‖x‖ ^ 2) (a := 1) (ι := I)
  let _ : HasGaussianIntegral (1 / 2 + 1 * Fintype.card I) columnForm :=
    GRH.instHasGaussianIntegralProdHAddRealFstSnd (q := fun x : ℝ ↦ x ^ 2)
      (q' := fun x : I → ℂ ↦ ∑ i, ‖x i‖ ^ 2)
  let _ : BorelSpace Pair := Prod.borelSpace
  let _ : BorelSpace Lower := Prod.borelSpace
  let _ : BorelSpace Unipotents := Prod.borelSpace
  let _ : BorelSpace Middle := Prod.borelSpace
  let _ : BorelSpace V := Prod.borelSpace
  let _ : (volume : Measure Pair).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let _ : (volume : Measure Lower).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let _ : (volume : Measure Unipotents).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let _ : (volume : Measure Middle).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let _ : SFinite (volume : Measure Middle) := by
    change SFinite ((volume : Measure (ℝ × (I → ℂ))).prod (volume : Measure Unipotents))
    exact Measure.prod.instSFinite
  let _ : (volume : Measure V).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let _ : HasGaussianIntegral (V := Pair) _ _ := inferInstance
  let _ : HasGaussianIntegral (V := Lower) _ _ := inferInstance
  let _ : HasGaussianIntegral (V := Unipotents) _ _ := inferInstance
  let _ : HasGaussianIntegral (V := Middle) _ _ :=
    GRH.instHasGaussianIntegralProdHAddRealFstSnd (V := ℝ × (I → ℂ)) (W := Unipotents)
  let gauss_row : HasGaussianIntegral (V := A → ℂ) (1 * Fintype.card A)
      (fun x ↦ ∑ i, ‖x i‖ ^ 2) :=
    HasGaussianIntegral.pi (V := ℂ) (q := fun x ↦ ‖x‖ ^ 2) (a := 1) (ι := A)
  let _ : HasGaussianIntegral (V := Matrix A A ℂ) (1 * Fintype.card A * Fintype.card A)
      (fun x ↦ ∑ i, ∑ j, ‖x i j‖ ^ 2) := gauss_row.pi
  let _ : HasGaussianIntegral (V := V) _ _ :=
    GRH.instHasGaussianIntegralProdHAddRealFstSnd (V := Matrix A A ℂ) (W := Middle)
  refine HasGaussianIntegral.exists_measurePreserving_equiv (V := V)
    (@chartCoords 𝔰 ∘ₗ skewOfReal) ?_ ?_
  · intro y
    simp [chartCoords, mul_inclMatrix, conjTranspose_inclMatrix_mul]
    simp [columnForm, skewOfReal, div_pow,
      Fintype.sum_eq_add_sum_subtype_ne _ 𝔰.k₀, RCLike.norm_sq_eq_def]
    ring_nf
    simp only [dual_frame_ne_bessel_frame, ite_false]
    have twice_half (x : ℝ) : x * (2 : ℝ)⁻¹ * 2 = x := by ring
    simp only [twice_half]
    simp only [sum_add_distrib]
    rw [sum_dual_frame (𝔰 := 𝔰) (fun i ↦ ∑ j, y i (𝔰.besselFrame j) ^ 2)]
    rw [sum_dual_frame (𝔰 := 𝔰) (fun i ↦ ∑ j, y (𝔰.besselFrame j) i ^ 2)]
    have row (i : 𝔰.BesselIndex) : (∑ j, y i (𝔰.besselFrame j) ^ 2) =
        (∑ j : Fin 𝔰.ϱ, y i (.inl j) ^ 2) + y i 𝔰.z ^ 2 :=
      sum_bessel_frame (𝔰 := 𝔰) (y i · ^ 2)
    have col (i : 𝔰.BesselIndex) : (∑ j, y (𝔰.besselFrame j) i ^ 2) =
        (∑ j : Fin 𝔰.ϱ, y (.inl j) i ^ 2) + y 𝔰.z i ^ 2 :=
      sum_bessel_frame (𝔰 := 𝔰) (y · i ^ 2)
    simp only [row, col, sum_add_distrib]
    simp only [Shape.indexX₀, Shape.z, eStar]
    simp_rw [@sum_comm (Fin _) _ (@Subtype 𝔰.κ _)]
    have inverse_square : (√(2 : ℝ))⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
    simp only [inverse_square, Finset.sum_neg_distrib]
    ring_nf
    have doubled_sum (f : I → ℝ) : (∑ i, f i * (1 / 2)) * 2 = ∑ i, f i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [doubled_sum (fun i ↦ y (𝔰.indexX₀ i.val) 𝔰.z ^ 2),
      doubled_sum (fun i ↦ y 𝔰.z (𝔰.indexX₀ i.val) ^ 2)]
    simp only [Shape.indexX₀, Shape.z]
    apply sub_eq_zero.mp
    ring_nf!
    exact sub_eq_zero.mpr Finset.sum_comm
  · have card_subtype : Fintype.card I + 1 = Fintype.card 𝔰.κ := by
      have positive : 0 < Fintype.card 𝔰.κ := @Fintype.card_pos _ _ ⟨𝔰.k₀⟩
      have singleton : Fintype.card {i : 𝔰.κ // i = 𝔰.k₀} = 1 := Fintype.card_unique
      change Fintype.card {i : 𝔰.κ // ¬ i = 𝔰.k₀} + 1 = _
      rw [Fintype.card_subtype_compl, singleton]
      omega
    simp only [V, Middle, Unipotents, Lower, Pair, A, B, Module.finrank_prod, finrank_matrix,
      Module.finrank_pi_fintype, Complex.finrank_real_complex, Module.finrank_self,
      Fintype.card_fin, Fintype.card_sum, Fintype.card_unit, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← card_subtype]
    simp only [Nat.cast_id]
    ring

private lemma skewCoords_besselTangent_dual {𝔰 : Shape}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) :
    (skewCoords (besselTangent v)).submatrix eStar eStar = v.2.2 := by
  have injective : Function.Injective (eStar : Fin 𝔰.ϱ → 𝔰.BesselIndex) :=
    Sum.inr_injective.comp Sum.inr_injective
  have block : (besselTangent v).submatrix eStar eStar = skewOfReal v.2.2 :=
    Matrix.ext fun i j ↦ besselTangent_dual_block v i j
  rw [skewCoords_submatrix _ _ injective, block, skewCoords_skewOfReal]

private lemma skewCoords_besselTangent_definite {𝔰 : Shape}
    (v : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams) :
    (skewCoords (besselTangent v)).submatrix 𝔰.indexX₀ 𝔰.indexX₀ = skewCoords v.1 := by
  have injective : Function.Injective 𝔰.indexX₀ := by
    intro i j h
    exact Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))
  have block : (besselTangent v).submatrix 𝔰.indexX₀ 𝔰.indexX₀ = v.1 :=
    Matrix.ext fun i j ↦ besselTangent_definite_block v i j
  rw [skewCoords_submatrix _ _ injective, block]

private lemma sectionDerivative_on_frame {𝔰 : Shape} {Z : 𝔰.FrameMat}
    {D : 𝔰.FrameMat →L[ℝ] Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ}
    (hD : HasFDerivAt (sectionMatrix (𝔰 := 𝔰)) D Z) (v : 𝔰.FrameMat) :
    𝔰.frameColsᴴ * 𝔰.J₁ * (D v * 𝔰.frameCols) = v := by
  let L : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ →ₗ[ℝ] 𝔰.FrameMat :=
    mulLeftLinearMap (Fin (𝔰.ϱ + 1)) ℝ (𝔰.frameColsᴴ * 𝔰.J₁) ∘ₗ
      mulRightLinearMap 𝔰.BesselIndex ℝ 𝔰.frameCols
  have left : HasFDerivAt (fun x ↦ L (sectionMatrix x))
      (L.toContinuousLinearMap.comp D) Z :=
    L.toContinuousLinearMap.hasFDerivAt.comp Z hD
  have right : HasFDerivAt (fun x ↦ L (sectionMatrix x)) (.id ℝ 𝔰.FrameMat) Z :=
    (hasFDerivAt_id (𝕜 := ℝ) Z).congr_of_eventuallyEq
      (.of_forall (@frameCols_gram_sectionMatrix 𝔰))
  exact congrArg (fun f : 𝔰.FrameMat →L[ℝ] 𝔰.FrameMat ↦ f v) (left.unique right)

/-- For some measure-preserving real-linear identification e of the parameter space, at every p
with Z in Ω the chart `openCellChart` is differentiable and its logarithmic derivative has
|det| equal to g(Z)^{|κ|−1} times two Cayley weights `cayleyDensity`; g(Z) = |det Z|² − |D_ϱ|²
(`gramDiscReal`), D_ϱ the leading principal minor of order ϱ of Z. -/
lemma openCellChart_jacobian {𝔰 : Shape} : ∃ e : _ ≃ₗ[ℝ] _, MeasurePreserving e ∧
  ∀ p ∈ 𝔰.openCell ×ˢ Set.univ, DifferentiableAtU (@openCellChart 𝔰) p ∧
  |(e.symm.toLinearMap ∘ₗ skewCoords ∘ₗ logDerivU openCellChart p).det| =
      gramDiscReal p.1 ^ (𝔰.k - 1) *
  (cayleyDensity 1 (skewColumnEquiv 𝔰.k₀ (p.2.1, 0)) * cayleyDensity 1 p.2.2.2.1) := by
  cases Nat.exists_eq_add_of_lt (@Fintype.card_pos _ _ ⟨𝔰.k₀⟩)
  refine exists_symm_eq_chartCoords_skewOfReal.imp fun e ↦ .imp_right fun _ p ⟨hp@⟨_, _⟩, _⟩ ↦ ?_
  obtain ⟨⟨sectionDerivative, hγ⟩, s⟩ := differentiableAt_sectionMatrix hp,
    hasStrictFDerivAt_snd (𝕜 := ℝ) (p := p)
  obtain ⟨⟨a⟩, b, γ, d⟩ :=
    logDerivU_unipotentOf_mul_embedH (((skewColumnEquiv _).hasStrictFDerivAt.comp p (s.fst.prodMk
    (hasStrictFDerivAt_const ..))).prodMk s.snd.fst).hasFDerivAt,
    logDerivU_unipotentOf_mul_embedH s.snd.snd.hasFDerivAt, (hγ.congr_of_eventuallyEq
    (gramSection_eventuallyEq hp)).comp p hasFDerivAt_fst, cornerDefect_pos hp; extract_lets F at b
  have h : DifferentiableAtU openCellChart p := (a.mul ⟨_, γ⟩).mul
    (by simpa only [Ring.inverse_unit] using! b.1.inverse ⟨_, rfl⟩)
  let Δ := @diagLast 𝔰 (√(cornerDefect p.1))⁻¹
  let R := frameChange 𝔰
  let M A B := 𝔰.frameCols * ((A * Δ - 1) * 𝔰.frameColsᴴ + B * Δ * 𝔰.dualFrameColsᴴ)
  let K := 1 + M p.1⁻¹ (sectionCoeff p.1ᴴ)
  have : (gramSection p.1).val.val * K = R + M (sectionCoeff p.1) p.1ᴴ⁻¹ := by
    simp +zetaDelta [coe_gramSection, *, frameChange,
      mul_mul_eq_of_mul_eq (diagLast_sqrt_mul_inv _)]
    abel
  have q v A B : besselTangent v * M A B = 0 ∧
    (M A B)ᴴ * besselTangent v = 0 := by simp [M, besselTangent]
  have t := abs_det_skew_congruence e.symm (F p * K) (skewCoords ∘ₗ logDerivU openCellChart p)
  generalize hT : (e.symm.toLinearMap ∘ₗ _ : End ..) = T at t
  have hT w : T w = _ := .trans (by simp [← hT, conjTranspose_logDerivU, *])
    congr(chartCoords (Kᴴ * $(sub_eq_of_eq_add (logDerivU_mul h b.1 w)) * K)).symm
  have logFormula w : logDerivU (fun x ↦ gramSection x.1) p w =
      ((gramSection p.1).val.valᴴ * 𝔰.J₁) * sectionDerivative w.1 := by
    unfold logDerivU
    exact congrArg (fun f : _ →L[ℝ] _ ↦ ((gramSection p.1).val.valᴴ * 𝔰.J₁) * f w) γ.fderiv
  simp only [ne_eq, openCellChart, F, inv_mul_cancel_right, logDerivU_mul a ⟨_, γ⟩,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', zero_apply, ContinuousLinearEquiv.coe_coe,
    skewAdjointPart_apply_coe, invOf_eq_inv, map_smul, map_sub, Matrix.mul_assoc,
    Matrix.mul_sub, Matrix.mul_add,
    mul_mul_eq_of_mul_eq (conjTranspose_mul _ K).symm, conjTranspose_add, Matrix.add_mul,
    mul_mul_eq_of_mul_eq (q ..).2, zero_mul, add_zero, Matrix.sub_mul, map_add, *] at hT
  rw [det_mul, det_one_add_mul_comm, det_eq_mul_of_block_triangular, det_eq_mul_of_block_triangular,
    abs_mul, abs_mul, det_mulLeft_mulRight_real (p.1ᴴ⁻¹ *
    Δ)ᴴ (p.1⁻¹ * Δ), abs_det_logDerivU_col_eq_cayleyDensity, ← LinearMap.det_conj _ (.prodAssoc ..),
    det_eq_mul_of_block_triangular, det_mulLeft_mulRight_real 1 (cayleyChart 1 (skewColumnEquiv _
    (p.2.1, 0))).val.val, det_eq_mul_of_block_triangular 1, det_eq_mul_of_block_triangular
    (skewCoords ∘ₗ logDerivU (cayleyChart 1) p.2.2.2.1), det_eq_mul_of_block_triangular _ _
    (LinearMap.id.ext _), det_mulLeft_mulRight_real 1 (cayleyChart 1 p.2.2.2.1).val.val] at t
  · simpa [abs_det_logDerivU_cayleyChart, mul_pow, pow_mul, Δ, diagLast, d.le, abs_of_pos, *,
      gramDiscReal_eq, prod_univ_castSucc, pow_add, field] using t.symm
  all_goals simp only [LinearEquiv.prodAssoc, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
    EquivLike.coe_coe, AddEquiv.coe_prodAssoc, Equiv.invFun_as_coe,
    AddEquiv.coe_toEquiv_symm, AddEquiv.coe_prodAssoc_symm, ne_eq, LinearEquiv.symm_mk,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, LinearMap.coe_snd,
    LinearMap.coe_inr, Function.comp_apply, Equiv.prodAssoc_symm_apply, Prod.mk_zero_zero,
    hT, chartCoords, Matrix.mul_assoc, skewColumnEquiv_spec, submatrix_apply, ↓reduceIte,
    Prod.neg_mk, map_zero, Prod.fst_zero, Matrix.zero_mul, Prod.snd_zero, conjTranspose_zero,
    Matrix.mul_zero, star_zero, sub_self, smul_zero, add_zero, zero_mul, mul_zero,
    zero_sub, neg_neg, Matrix.mul_add, mul_one, Matrix.add_mul, map_add, Prod.mk_add_mk,
    conjTranspose_add,
    conjTranspose_one, fun v A B ↦ (q v A B).1, one_mul, fun v A B ↦ (q v A B).2,
    Prod.mk_sub_mk, sub_neg_eq_add, Equiv.prodAssoc_apply, mulLeftLinearMap_one,
    LinearMap.comp_id, mulRightLinearMap_apply, K, LinearMap.id_coe, id_eq,
    one_apply_eq_self, ContinuousLinearEquiv.toLinearEquiv_symm, LinearMap.coe_fst,
    LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearMap.coe_inl, Prod.mk.injEq,
    mulRightLinearMap_mul, conjTranspose_mul, mulLeftLinearMap_mul, mulLeftLinearMap_apply]
  rotate_right
  · exact fun _ ↦ .trans (by simp [R, frameChange, M, besselTangent])
      congr(_ * (_ * ($(sectionDerivative_on_frame hγ _) * _)))
  · intro v
    exact besselTangent_cross_block _
  · exact fun x ↦ (skewCoords_besselTangent_dual (𝔰 := 𝔰) (0, 0, x)).symm
  · exact fun _ ↦ skewCoords_besselTangent_definite _
  · intro v
    simp only [R, fun w ↦ (transport_tangent_blocks w).1, skewCoords_besselTangent_inl, sub_zero]
  · intro v
    simp only [R, fun w ↦ (transport_tangent_blocks w).2.1, besselTangent_submatrix_inl, sub_zero]
  · intro v
    let L : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams :=
      (logDerivU (cayleyChart 1) ((skewColumnEquiv 𝔰.k₀) (p.2.1, 0))
          ((skewColumnEquiv 𝔰.k₀) (v.1, 0)),
        v.2.1.1 * (cayleyChart 1 ((skewColumnEquiv 𝔰.k₀) (p.2.1, 0))).val.val,
        v.2.1.2 + (2 : ℝ)⁻¹ • (skewCoords (p.2.2.1.1 * v.2.1.1ᴴ) -
          skewCoords (star (p.2.2.1.1 * v.2.1.1ᴴ))))
    let R' : Matrix 𝔰.κ 𝔰.κ ℂ × 𝔰.UnipotentParams :=
      ((logDerivU (cayleyChart 1) p.2.2.2.1) v.2.2.1,
        v.2.2.2.1 * (cayleyChart 1 p.2.2.2.1).val.val,
        v.2.2.2.2 + (2 : ℝ)⁻¹ • (skewCoords (p.2.2.2.2.1 * v.2.2.2.1ᴴ) -
          skewCoords (star (p.2.2.2.2.1 * v.2.2.2.1ᴴ))))
    have coordinates := transport_tangent_column_coordinates L R'
    exact coordinates

/-- The chart `openCellChart` is injective where Z lies in the open cell. -/
lemma openCellChart_injOn {𝔰 : Shape} : (𝔰.openCell ×ˢ Set.univ).InjOn openCellChart := by
  have u : (fun q ↦ (@unipotentOf 𝔰 q).val.val * 𝔰.dualCols).Injective := fun _ _ e ↦ by
    simpa [by simpa using congr(𝔰.definiteColsᴴ * $e),
      Prod.ext_iff] using congr(skewCoords (𝔰.isotropicColsᴴ * $e))
  rintro ⟨Z, _, q, _, r⟩ ⟨hZ⟩ ⟨_, _, p, _, s⟩ ⟨⟩ e
  cases by simpa [openCellChart, realFrameGram_mul_invariant, realFrameGram_gramSection,
    Subgroup.mul_mem_sup, unipotentOf_mem_besselU0, *] using congr(realFrameGram $e)
  have c {x g} (e : openCellChart (Z, x) = g) := by
    simpa [coe_gramSection, hZ.1, hZ, diagLast_sqrt_mul_inv] using congr($(eq_mul_of_mul_inv_eq
      e).val.val * (𝔰.frameCols * Z⁻¹ * @diagLast 𝔰 (√(cornerDefect Z))⁻¹))
  obtain ⟨this, e1⟩ := @u q p, (c e).trans (c rfl).symm
  simp [entrywise, inclMatrix, forall_and] at e1 this
  simp [openCellChart, cayleyChart_col_injective _ (funext e1.2.2), e1.1.elim this] at e ⊢
  simp_all [@u r s, by simpa [Units.val_inj, cayleyChart_injOn.eq_iff] using
    congr(𝔰.definiteColsᴴ * $(e).val.val * 𝔰.definiteCols)]

open Real Fintype Metric

/-- Let M ≥ 8(ϱ+1), 𝐠(Z) ≥ M⁻¹, all |Z_ab| ≤ M², P ≥ M^{9(ϱ+1)} and ‖Z' − Z‖ < P⁻⁶. Then 𝐠(Z') ≥
𝐠(Z)/2, Z' lies in Ω (`Shape.openCell`), and ‖Z'⁻¹‖, ‖Z'‖, δ(Z')^{−1/2} ≤ P, with δ =
`cornerDefect`. -/
lemma mem_openCell_and_bounds_of_near {𝔰 M P Z Z'} (hg : M⁻¹ ≤
  @gramDiscReal 𝔰 Z) (hM : 8 * (𝔰.ϱ + 1) ≤ M) (hZ : ∀ a b, ‖Z a b‖ ≤ M ^ 2) (hP : M ^ (9 * 𝔰.n) ≤
  P) (h : Z' ∈ ball Z (P ^ 6)⁻¹) : gramDiscReal Z / 2 ≤ gramDiscReal Z' ∧ IsBoundedInCell Z' P := by
  have ⟨r, m, _, _⟩ : 𝔰.n ≤ M ∧ 2 ≤ M ∧ M ≤ P ∧ 1 ≤ P := by grind [le_self_pow₀]
  have p n := hP.trans' ∘ pow_le_pow_right₀ (m := n) (by grind)
  have k := h.out.trans_le (c := 1) (by bound)
  have z {Y} (h : dist Y Z < 1) a b : ‖Y a b‖ ≤ M ^ 3 := by
    grw [norm_le_insert', hZ, ← Y.sub_apply, norm_apply_le_l2_opNorm, ← dist_eq_norm]; nlinarith
  have s l := (abs_norm_sub_norm_le ..).trans ((norm_sub_le_of_holomorphic_bdd (f :=
    (leadingMinor · l ^ 2)) (fun _ _ ↦ ⟨by
      simp only [leadingMinor, det_apply, Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
      fun_prop, by grw
    [norm_pow, leadingMinor, norm_det_le_norm_pow, l2_opNorm_le_of_apply
    (by tauto), ← sq, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, p, l.is_le, r, p] <;> lia⟩)
    _ k).trans (c := M⁻¹ / 4) (by grw [mem_ball_iff_norm.1 h]; field_simp; nlinarith))
  have ⟨g, a⟩ : gramDiscReal Z ≤ 2 * gramDiscReal Z' ∧ 0 < gramDiscReal Z' := by
    simp_all [Fin.forall_fin_succ', gramDiscReal, leadingMinor, frameDisc, mul_conj',
      ← ofReal_pow]; grind [inv_pos]
  have ⟨n, corner⟩ := mem_openCell_iff.2 a
  have detPositive : 0 < ‖Z'.det‖ := norm_pos_iff.mpr n
  have cornerPositive : 0 < cornerDefect Z' := by
    simpa [cornerDefect, sq_lt_one_iff_abs_lt_one] using corner
  have sqrtPositive : 0 < √(cornerDefect Z') := Real.sqrt_pos.2 cornerPositive
  have sqrtBound : √(cornerDefect Z') ≤ 1 :=
    Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))
  have productPositive := mul_pos detPositive sqrtPositive
  have positiveM : 0 < M := by linarith
  have small : M⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ positiveM (by norm_num)).2 m
  have halfInverse : M⁻¹ ^ 2 ≤ gramDiscReal Z' := by
    have := mul_le_mul_of_nonneg_left small (inv_nonneg.mpr positiveM.le)
    nlinarith
  have productSquared : (‖Z'.det‖ * √(cornerDefect Z')) ^ 2 = gramDiscReal Z' := by
    rw [gramDiscReal_eq n, mul_pow, Real.sq_sqrt cornerPositive.le]
  have productInverse : (‖Z'.det‖ * √(cornerDefect Z'))⁻¹ ≤ M := by
    apply (inv_le_comm₀ productPositive positiveM).2
    exact (sq_le_sq₀ (inv_nonneg.mpr positiveM.le) productPositive.le).1
      (productSquared ▸ halfInverse)
  have detInverse : ‖Z'.det‖⁻¹ ≤ M := by
    apply le_trans _ productInverse
    exact (inv_le_inv₀ detPositive productPositive).2
      (mul_le_of_le_one_right (norm_nonneg _) sqrtBound)
  have sqrtInverse : (√(cornerDefect Z'))⁻¹ ≤ ‖Z'.det‖ * M := by
    rw [mul_inv] at productInverse
    exact (inv_mul_le_iff₀ detPositive).1 productInverse
  simp only [IsBoundedInCell, mem_openCell_iff, Z'.inv_def, Ring.inverse_eq_inv',
    norm_smul, norm_inv]
  grw [detInverse, l2_opNorm_le_of_apply (by
    simp_intro .. [adjugate_fin_succ_eq_det_submatrix']
    grw [norm_det_le_norm_pow, l2_opNorm_le_of_apply (by tauto), ← sq, Fintype.card_fin,
      𝔰.ϱ.le_succ, r]),
    sqrtInverse, norm_det_le_norm_pow, l2_opNorm_le_of_apply (z k), ← sq, Fintype.card_fin, r]
  ring_nf
  rw [← pow_add, ← pow_add]
  refine ⟨by linarith, a, p _ ?_, p _ ?_, p _ ?_⟩ <;> simp only [Shape.n] <;> omega

lemma euclidean_enorm_sq_eq_sum {I} [Fintype I] (u : EuclideanSpace ℂ I) : ‖u‖ₑ ^ 2 =
  ∑ i, ‖u i‖ₑ ^ 2 := by
  simp only [eNorm_eq_nnNorm, u.nnNorm_eq, ← ENNReal.coe_pow, ← ENNReal.ofNNReal_finsetSum,
    NNReal.sq_sqrt]

end GRH
