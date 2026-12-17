/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Section
public import LeanPool.OrdinaryChowla.StepDrop.Transport
public import LeanPool.OrdinaryChowla.Progressions.Linear.RationalMatrixSeparation
public import LeanPool.OrdinaryChowla.Progressions.Estimates.ImageRepresentatives

/-! # Uniform bounds for linear transport of group polynomials -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators Matrix

namespace Chowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e) (A : L →ₗ[ℚ] M)

theorem real_matrix (x : ℝ ⊗[ℚ] L) :
    (E.basis.baseChange ℝ).equivFun (A.baseChange ℝ x) =
      (fun i j => ((LinearMap.toMatrix D.basis E.basis A i j : ℚ) : ℝ)) *ᵥ
        ((D.basis.baseChange ℝ).equivFun x) := by
  have h : LinearMap.toMatrix (D.basis.baseChange ℝ) (E.basis.baseChange ℝ) (A.baseChange ℝ) =
      (fun i j => ((LinearMap.toMatrix D.basis E.basis A i j : ℚ) : ℝ)) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, linearMap_baseChange_basis]
  have he := LinearMap.toMatrix_mulVec_repr (D.basis.baseChange ℝ) (E.basis.baseChange ℝ)
    (A.baseChange ℝ) x
  rw [h] at he
  exact he.symm

theorem real_slow {p W : ℝ} (hd : (d : ℝ) ≤ p)
    (hA : MatrixBound D E A p) (hW : 0 < W) (x : ℝ ⊗[ℚ] L)
    (hx : ∀ i, |(D.basis.baseChange ℝ).repr x i| ≤ Real.exp p / W) (i : Fin e) :
    |(E.basis.baseChange ℝ).repr (A.baseChange ℝ x) i| ≤ Real.exp (3 * p) / W := by
  change |(E.basis.baseChange ℝ).equivFun (A.baseChange ℝ x) i| ≤ _
  rw [real_matrix D E A]
  change |∑ j : Fin d, ((LinearMap.toMatrix D.basis E.basis A i j : ℚ) : ℝ) *
    (D.basis.baseChange ℝ).repr x j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, Real.exp p * (Real.exp p / W) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul _ (hx j) (abs_nonneg _) (Real.exp_pos _).le
      let q : ℚ := LinearMap.toMatrix D.basis E.basis A i j
      have hq : q = E.basis.repr (A (D.basis j)) i := LinearMap.toMatrix_apply _ _ _ _ _
      have hheight : rationalLogHeight q ≤ p := by rw [hq]; exact hA j i
      exact (rational_abs_real_le_numerator q).trans ((rationalLogHeight_le_iff _ _).mp hheight).1
    _ = d * (Real.exp p * (Real.exp p / W)) := by simp
    _ ≤ Real.exp p * (Real.exp p * (Real.exp p / W)) := by
      have h := hd.trans (by linarith [Real.add_one_le_exp p] : p ≤ Real.exp p)
      gcongr
    _ = _ := by rw [show 3 * p = p + (p + p) by ring, Real.exp_add, Real.exp_add]; ring

variable (hA : Filtered D.filtration E.filtration A)
  (g : PolyGroup D.filtration.realification)

theorem transport_slow {p H : ℝ} (_hp : 0 ≤ p) (hd : (d : ℝ) ≤ p)
    (h : MatrixBound D E A p) (hH : 0 < H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g) :
    E.filtration.PolynomialSlowBound E.basis wt (fun _ => H) (Real.exp (3 * p))
      (transport D.filtration E.filtration A hA g) := by
  intro α i
  rw [transport_coeff]
  exact real_slow D E A hd h (monomialScale_pos _ (fun _ => hH) _) _ (hg α) i

theorem transport_grid {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (he : (e : ℝ) ≤ p)
    (h : MatrixBound D E A p) {m : ℕ} (hm : 0 < m) (hm' : (m : ℝ) ≤ Real.exp p)
    (hg : D.filtration.PolynomialRationalGrid D.basis wt m g) :
    ∃ m' : ℕ, 0 < m' ∧ (m' : ℝ) ≤ Real.exp ((p + 3) ^ 4) ∧
      E.filtration.PolynomialRationalGrid E.basis wt m'
        (transport D.filtration E.filtration A hA g) := by
  let B := LinearMap.toMatrix D.basis E.basis A
  refine ⟨matrixDenominator B * m, Nat.mul_pos (matrixDenominator_pos B) hm, ?_, ?_⟩
  · have hB (i j) : RationalHeightLE (B i j) ⌈Real.exp p⌉₊ := by
      rw [show B i j = E.basis.repr (A (D.basis j)) i from LinearMap.toMatrix_apply _ _ _ _ _]
      exact rationalHeightLE_ceil_exp (h j i)
    rw [Nat.mul_comm]
    have hmb := matrixDenominator_allowance_le_exp B m _ hB (show 0 ≤ p + 1 by linarith)
      (by simp; linarith) (by simp;linarith)
      (ceil_exp_le_exp_add_one hp) (hm'.trans (Real.exp_le_exp.mpr (by linarith)))
    rwa [show p + 1 + 2=p + 3 by ring] at hmb
  · obtain ⟨z, hz⟩ := hg
    have hgrid (α : Unit →₀ ℕ) :
        (E.basis.baseChange ℝ).equivFun
          (coefficients ((transport D.filtration E.filtration A hA g).coord :
            VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] M)) α) ∈ realDenominatorGrid (matrixDenominator
              B * m) := by
      rw [transport_coeff, real_matrix D E A]
      exact real_matrix_denominator_grid B m _ ⟨fun i => z (α, i), funext fun i =>
        congrFun hz (α, i)⟩
    choose v hv using hgrid
    exact ⟨fun t => v t.1 t.2, funext fun t => congrFun (hv t.1) t.2⟩

end Chowla.StepDrop
