/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CenteringDiamond

/-! Exact extraction of arbitrary traceless Kraus noise from a full defect,
then the actual whole-defect diamond estimate. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator Kronecker
namespace C113.SchattenOne.Centering
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "Map" => Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ

/-- Left multiplication by `A` followed by right multiplication by `B`. -/
def sandwichMap (A B : Matrix n n ℂ) : Map := (rightMulMap B).comp (leftMulMap A)

omit [Nonempty n] in
@[simp] lemma sandwichMap_apply (A B X : Matrix n n ℂ) : sandwichMap A B X = A * X * B := rfl

omit [Nonempty n] in
lemma leftAverage_sandwich (A B : Matrix n n ℂ) :
    leftAverage (sandwichMap A B) = sandwichMap (twirl A) B := by
  apply LinearMap.ext; intro X
  simp only [leftAverage, LinearMap.smul_apply, LinearMap.sum_apply, leftTranslate,
    LinearMap.comp_apply, leftMulMap, sandwichMap_apply]
  change (Fintype.card (twirlIndex n) : ℂ)⁻¹ •
    (∑ a : twirlIndex n, (twirlMatrix a)ᴴ * (A * (twirlMatrix a * X) * B)) = twirl A * X * B
  simp only [twirl, smul_mul_assoc, Matrix.sum_mul, Matrix.mul_assoc]

omit [Nonempty n] in
lemma rightAverage_sandwich (A B : Matrix n n ℂ) :
    rightAverage (sandwichMap A B) = sandwichMap A (twirl B) := by
  apply LinearMap.ext; intro X
  simp only [rightAverage, LinearMap.smul_apply, LinearMap.sum_apply, rightTranslate,
    LinearMap.comp_apply, rightMulMap, sandwichMap_apply]
  change (Fintype.card (twirlIndex n) : ℂ)⁻¹ •
    (∑ a : twirlIndex n, A * (X * (twirlMatrix a)ᴴ) * B * twirlMatrix a) = A * X * twirl B
  simp only [twirl, mul_smul_comm, Matrix.mul_sum, Matrix.mul_assoc]

omit [Nonempty n] in
lemma leftAverage_sub (F G : Map) : leftAverage (F - G) = leftAverage F - leftAverage G := by
  apply LinearMap.ext; intro X
  simp only [leftAverage, LinearMap.smul_apply, LinearMap.sum_apply, leftTranslate,
    LinearMap.comp_apply, LinearMap.sub_apply, map_sub, Finset.sum_sub_distrib, smul_sub]

omit [Nonempty n] in
lemma rightAverage_sub (F G : Map) : rightAverage (F - G) = rightAverage F - rightAverage G := by
  apply LinearMap.ext; intro X
  simp only [rightAverage, LinearMap.smul_apply, LinearMap.sum_apply, rightTranslate,
    LinearMap.comp_apply, LinearMap.sub_apply, map_sub, Finset.sum_sub_distrib, smul_sub]

omit [Nonempty n] in
lemma leftAverage_add (F G : Map) : leftAverage (F + G) = leftAverage F + leftAverage G := by
  apply LinearMap.ext; intro X
  simp only [leftAverage, LinearMap.smul_apply, LinearMap.sum_apply, leftTranslate,
    LinearMap.comp_apply, LinearMap.add_apply, map_add, Finset.sum_add_distrib, smul_add]

omit [Nonempty n] in
lemma rightAverage_add (F G : Map) : rightAverage (F + G) = rightAverage F + rightAverage G := by
  apply LinearMap.ext; intro X
  simp only [rightAverage, LinearMap.smul_apply, LinearMap.sum_apply, rightTranslate,
    LinearMap.comp_apply, LinearMap.add_apply, map_add, Finset.sum_add_distrib, smul_add]

omit [Nonempty n] in
lemma leftAverage_sum {a : Type*} [Fintype a] (F : a → Map) :
    leftAverage (∑ i, F i) = ∑ i, leftAverage (F i) := by
  classical
  apply LinearMap.ext; intro X
  simp only [leftAverage, LinearMap.smul_apply, LinearMap.sum_apply, leftTranslate,
    LinearMap.comp_apply, map_sum]
  rw [Finset.sum_comm, Finset.smul_sum]

omit [Nonempty n] in
lemma rightAverage_sum {a : Type*} [Fintype a] (F : a → Map) :
    rightAverage (∑ i, F i) = ∑ i, rightAverage (F i) := by
  classical
  apply LinearMap.ext; intro X
  simp only [rightAverage, LinearMap.smul_apply, LinearMap.sum_apply, rightTranslate,
    LinearMap.comp_apply, map_sum]
  rw [Finset.sum_comm, Finset.smul_sum]

omit [Nonempty n] in
@[simp] lemma leftAverage_zero : leftAverage (0 : Map) = 0 := by
  apply LinearMap.ext; intro X
  simp [leftAverage, leftTranslate]

omit [Nonempty n] in
@[simp] lemma rightAverage_zero : rightAverage (0 : Map) = 0 := by
  apply LinearMap.ext; intro X
  simp [rightAverage, rightTranslate]

omit [Nonempty n] in
lemma centerMap_add (F G : Map) : centerMap (F + G) = centerMap F + centerMap G := by
  unfold centerMap
  rw [leftAverage_add]
  have he : F + G - (leftAverage F + leftAverage G) =
      (F - leftAverage F) + (G - leftAverage G) := by abel
  rw [he, rightAverage_add]
  abel

omit [Nonempty n] in
lemma centerMap_sub (F G : Map) : centerMap (F - G) = centerMap F - centerMap G := by
  unfold centerMap
  rw [leftAverage_sub]
  have he : F - G - (leftAverage F - leftAverage G) =
      (F - leftAverage F) - (G - leftAverage G) := by abel
  rw [he, rightAverage_sub]
  abel

omit [Nonempty n] in
lemma sandwich_one_left (A : Matrix n n ℂ) : sandwichMap A 1 = leftMulMap A := by
  apply LinearMap.ext; intro X; simp [leftMulMap]

omit [Nonempty n] in
lemma sandwich_one_right (B : Matrix n n ℂ) : sandwichMap 1 B = rightMulMap B := by
  apply LinearMap.ext; intro X; simp [rightMulMap]

lemma twirl_one : twirl (1 : Matrix n n ℂ) = 1 := by simp [twirl_scalar]

lemma leftAverage_rightMul (B : Matrix n n ℂ) : leftAverage (rightMulMap B) = rightMulMap B := by
  rw [← sandwich_one_right B, leftAverage_sandwich, twirl_one]

lemma rightAverage_leftMul (A : Matrix n n ℂ) : rightAverage (leftMulMap A) = leftMulMap A := by
  rw [← sandwich_one_left A, rightAverage_sandwich, twirl_one]

omit [Nonempty n] in
lemma leftAverage_leftMul (A : Matrix n n ℂ) :
    leftAverage (leftMulMap A) = leftMulMap (twirl A) := by
  rw [← sandwich_one_left A, leftAverage_sandwich, sandwich_one_left]

lemma centerMap_leftMul (A : Matrix n n ℂ) : centerMap (leftMulMap A) = 0 := by
  unfold centerMap
  rw [leftAverage_leftMul, rightAverage_sub, rightAverage_leftMul, rightAverage_leftMul]
  abel

lemma centerMap_rightMul (B : Matrix n n ℂ) : centerMap (rightMulMap B) = 0 := by
  simp [centerMap, leftAverage_rightMul]

omit [Nonempty n] in
lemma noiseOperator_eq_sum {a : Type*} [Fintype a] (L : a → Matrix n n ℂ) :
    (C113.noiseOperator L).toLinearMap = ∑ i, sandwichMap (L i) (L i)ᴴ := by
  apply LinearMap.ext; intro X
  simp [C113.noiseOperator, C113.noiseMap, LinearMap.sum_apply]

lemma leftAverage_noise_zero {a : Type*} [Fintype a] (L : a → Matrix n n ℂ)
    (hL : ∀ i, Matrix.trace (L i) = 0) : leftAverage (C113.noiseOperator L).toLinearMap = 0 := by
  rw [noiseOperator_eq_sum, leftAverage_sum]
  apply Finset.sum_eq_zero; intro i _
  rw [leftAverage_sandwich, twirl_scalar, hL i]
  apply LinearMap.ext; intro X; simp

lemma rightAverage_noise_zero {a : Type*} [Fintype a] (L : a → Matrix n n ℂ)
    (hL : ∀ i, Matrix.trace (L i) = 0) : rightAverage (C113.noiseOperator L).toLinearMap = 0 := by
  rw [noiseOperator_eq_sum, rightAverage_sum]
  apply Finset.sum_eq_zero; intro i _
  rw [rightAverage_sandwich, twirl_scalar, Matrix.trace_conjTranspose, hL i]
  apply LinearMap.ext; intro X; simp

lemma centerMap_noise {a : Type*} [Fintype a] (L : a → Matrix n n ℂ)
    (hL : ∀ i, Matrix.trace (L i) = 0) :
    centerMap (C113.noiseOperator L).toLinearMap = (C113.noiseOperator L).toLinearMap := by
  simp [centerMap, leftAverage_noise_zero L hL, rightAverage_noise_zero L hL]

/-- The difference of the completely positive maps from the two jump families. -/
def noiseDifference {a b : Type*} [Fintype a] [Fintype b]
    (L : a → Matrix n n ℂ) (R : b → Matrix n n ℂ) : Map :=
  (C113.noiseOperator L).toLinearMap - (C113.noiseOperator R).toLinearMap

lemma centerMap_full_defect {a b : Type*} [Fintype a] [Fintype b]
    (L : a → Matrix n n ℂ) (R : b → Matrix n n ℂ)
    (hL : ∀ i, Matrix.trace (L i) = 0) (hR : ∀ i, Matrix.trace (R i) = 0)
    (A B : Matrix n n ℂ) :
    centerMap (noiseDifference L R + leftMulMap A + rightMulMap B) = noiseDifference L R := by
  rw [centerMap_add, centerMap_add, centerMap_leftMul, centerMap_rightMul]
  simp only [add_zero, noiseDifference, centerMap_sub, centerMap_noise L hL, centerMap_noise R hR]

omit [Nonempty n] in
lemma noise_bddAbove {a : Type*} [Fintype a] (L : a → Matrix n n ℂ) :
    BddAbove (diamondValues (C113.noiseOperator L).toLinearMap) := by
  exact ⟨‖C113.jumpIntensity L‖, noise_diamondValues_le L⟩

omit [Nonempty n] in
lemma leftMul_bddAbove (A : Matrix n n ℂ) : BddAbove (diamondValues (leftMulMap A)) := by
  refine ⟨‖A‖, ?_⟩
  rintro r ⟨m, X, hX, rfl⟩
  exact (leftMul_amplification_norm_le A X).trans (mul_le_of_le_one_right (_root_.norm_nonneg A) hX)

omit [Nonempty n] in
lemma rightMul_bddAbove (A : Matrix n n ℂ) : BddAbove (diamondValues (rightMulMap A)) := by
  refine ⟨‖A‖, ?_⟩
  rintro r ⟨m, X, hX, rfl⟩
  exact (rightMul_amplification_norm_le A X).trans
    (mul_le_of_le_one_right (_root_.norm_nonneg A) hX)

theorem centered_noise_defect_diamond_le_four {a b : Type*} [Fintype a] [Fintype b]
    (L : a → Matrix n n ℂ) (R : b → Matrix n n ℂ)
    (hL : ∀ i, Matrix.trace (L i) = 0) (hR : ∀ i, Matrix.trace (R i) = 0)
    (A B : Matrix n n ℂ) :
    diamondNorm (noiseDifference L R) ≤
      4 * diamondNorm (noiseDifference L R + leftMulMap A + rightMulMap B) := by
  have hn := diamondValues_sub_bddAbove _ _ (noise_bddAbove L) (noise_bddAbove R)
  have hb := diamondValues_add_bddAbove _ _
    (diamondValues_add_bddAbove _ _ hn (leftMul_bddAbove A)) (rightMul_bddAbove B)
  have h := centerMap_diamond_le (noiseDifference L R + leftMulMap A + rightMulMap B) hb
  rwa [centerMap_full_defect L R hL hR A B] at h

end C113.SchattenOne.Centering
