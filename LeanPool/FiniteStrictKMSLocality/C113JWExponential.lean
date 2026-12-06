/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JWAlgebra
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Thermal conjugation of Jordan–Wigner operators by a matrix exponential. -/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Operator
open NormedSpace

noncomputable section

namespace C113
namespace JW

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private def leftRep : B →+* (B →L[ℂ] B) where
  toFun := ContinuousLinearMap.mul ℂ B
  map_one' := ContinuousLinearMap.ext fun x => one_mul x
  map_mul' := fun x y => ContinuousLinearMap.ext fun z => mul_assoc x y z
  map_zero' := ContinuousLinearMap.ext fun x => zero_mul x
  map_add' := fun x y => ContinuousLinearMap.ext fun z => add_mul x y z

private def rightRep : Bᵐᵒᵖ →+* (B →L[ℂ] B) where
  toFun x := (ContinuousLinearMap.mul ℂ B).flip x.unop
  map_one' := ContinuousLinearMap.ext fun x => mul_one x
  map_mul' := fun x y => ContinuousLinearMap.ext fun z => (mul_assoc z y.unop x.unop).symm
  map_zero' := ContinuousLinearMap.ext fun x => mul_zero x
  map_add' := fun x y => ContinuousLinearMap.ext fun z => mul_add z x.unop y.unop

private def ad (K : B) : B →L[ℂ] B :=
  leftRep K + rightRep (MulOpposite.op (-K))

omit [CompleteSpace B] in
private theorem ad_apply (K x : B) : ad K x = commutator K x := by
  change K * x + x * (-K) = K * x - x * K
  rw [mul_neg, sub_eq_add_neg]

private theorem exp_ad_apply (K x : B) : exp (ad K) x = exp K * x * exp (-K) := by
  let _ : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  let _ : NormedAlgebra ℚ (B →L[ℂ] B) := .restrictScalars ℚ ℂ (B →L[ℂ] B)
  have hL : Continuous (leftRep (B := B)) :=
    (ContinuousLinearMap.mul ℂ B).continuous
  have hR : Continuous (rightRep (B := B)) :=
    (ContinuousLinearMap.mul ℂ B).flip.continuous.comp MulOpposite.continuous_unop
  have hC : Commute (leftRep K) (rightRep (MulOpposite.op (-K))) :=
    ContinuousLinearMap.ext fun y => (mul_assoc K y (-K)).symm
  rw [ad, NormedSpace.exp_add_of_commute hC, ← NormedSpace.map_exp leftRep hL,
    ← NormedSpace.map_exp rightRep hR, exp_op]
  exact (mul_assoc (exp K) x (exp (-K))).symm

private def weightedColumn {ι : Type*} [Fintype ι] (c : ι → B) (j : ι) :
    Matrix ι ι ℂ →L[ℂ] B :=
  ∑ i, (show Matrix ι ι ℂ →L[ℂ] ℂ from
    { toLinearMap := Matrix.entryLinearMap ℂ ℂ i j
      cont := (continuous_apply j).comp (continuous_apply i) }).smulRight (c i)

omit [CompleteSpace B] in
private theorem weightedColumn_apply {ι : Type*} [Fintype ι]
    (c : ι → B) (j : ι) (U : Matrix ι ι ℂ) :
    weightedColumn c j U = ∑ i, U i j • c i := by
  simp [weightedColumn]
  rfl

/-- An invariant operator family for the commutator evolves by the coefficient exponential. -/
theorem gibbs_exp_intertwiner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → B) (K : B) (Q : Matrix ι ι ℂ)
    (h : ∀ j, commutator K (c j) = ∑ i, Q i j • c i) (j : ι) :
    exp K * c j * exp (-K) = ∑ i, exp Q i j • c i := by
  classical
  have hp : ∀ p : ℕ, ∀ j, (ad K ^ p) (c j) = ∑ i, (Q ^ p) i j • c i := by
    intro p
    induction p with
    | zero =>
        intro j
        simp [Matrix.one_apply, Finset.sum_ite_eq', ite_smul]
    | succ p ih =>
        intro j
        simp only [pow_succ', mul_apply_eq_comp, ih, map_sum, map_smul, ad_apply, h,
          Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  let ev := ContinuousLinearMap.apply ℂ B (c j)
  have he : (∑ i, exp Q i j • c i) = weightedColumn c j (exp Q) :=
    (weightedColumn_apply _ _ _).symm
  rw [← exp_ad_apply, he]
  change ev (exp (ad K)) = weightedColumn c j (exp Q)
  rw [exp_eq_tsum ℂ, exp_eq_tsum ℂ, ev.map_tsum (expSeries_summable' (𝕂 := ℂ) (ad K)),
    (weightedColumn c j).map_tsum (expSeries_summable' (𝕂 := ℂ) Q)]
  refine tsum_congr fun p => ?_
  simp only [map_smul, ev, ContinuousLinearMap.apply_apply, weightedColumn_apply, hp]

/-- Exact A.2 conjugation for the quadratic open chain. -/
theorem MajoranaCAR.gibbs_conjugation {m : ℕ} {c : Fin (m + 1) → B}
    (hc : MajoranaCAR c) (γ : Fin m → ℝ) (β : ℝ) (j : Fin (m + 1)) :
    exp (gibbsExponent c γ β) * c j * exp (-gibbsExponent c γ β) =
      ∑ i, exp (skewJacobi γ β) i j • c i :=
  gibbs_exp_intertwiner c _ _ (hc.gibbs_commutator γ β) j

/-- Actual Gibbs conjugation preserves all canonical anticommutation relations. -/
theorem MajoranaCAR.exp_conjugate {ι : Type*} {c : ι → B}
    (hc : MajoranaCAR c) (K : B) :
    MajoranaCAR (fun j => exp K * c j * exp (-K)) := by
  let _ : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have hi : exp (-K) * exp K = 1 := by
    rw [← exp_add_of_commute (Commute.refl K).neg_left, neg_add_cancel, exp_zero]
  have hi' : exp K * exp (-K) = 1 := by
    rw [← exp_add_of_commute (Commute.refl K).neg_right, add_neg_cancel, exp_zero]
  have hm (a b : B) :
      (exp K * a * exp (-K)) * (exp K * b * exp (-K)) =
        exp K * (a * b) * exp (-K) := by
    calc
      _ = exp K * a * (exp (-K) * exp K) * b * exp (-K) := by simp only [mul_assoc]
      _ = _ := by rw [hi, mul_one, mul_assoc (exp K) a b]
  constructor
  · intro i
    rw [hm, hc.square i, mul_one, hi']
  · intro i j h
    rw [hm, hm, hc.anti i j h, mul_neg, neg_mul]

/-- The transformed linear Majoranas, given by their coefficient matrix, retain the CAR. -/
theorem MajoranaCAR.exp_skewJacobi_car {m : ℕ} {c : Fin (m + 1) → B}
    (hc : MajoranaCAR c) (γ : Fin m → ℝ) (β : ℝ) :
    MajoranaCAR (fun j => ∑ i, exp (skewJacobi γ β) i j • c i) := by
  simp_rw [← hc.gibbs_conjugation γ β]
  exact hc.exp_conjugate _


theorem gibbs_coefficient_orthogonal {m : ℕ} (γ : Fin m → ℝ) (β : ℝ) :
    (exp (skewJacobi γ β))ᵀ * exp (skewJacobi γ β) = 1 := by
  rw [← Matrix.exp_transpose, skewJacobi_transpose, ← Matrix.exp_add_of_commute _ _
    (Commute.refl (skewJacobi γ β)).neg_left, neg_add_cancel, exp_zero]

end JW
end C113
