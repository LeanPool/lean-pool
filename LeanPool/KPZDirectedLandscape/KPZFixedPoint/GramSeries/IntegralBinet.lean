/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.MixedFubini
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Parameter Cauchy–Binet by the Leibniz expansions at a fixed observation tuple.

The one-coordinate factors are integrable even for a repeated observation
coordinate. Coordinatewise integration then leaves the relative permutation
sum of the determinant, with one copy per permutation.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : ℝ)

private theorem rankOne_relative_perm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (τ : Equiv.Perm (Fin k)) :
    (∑ σ : Equiv.Perm (Fin k), ((ε σ) * (ε τ)) * ∏ i, A (σ i) (τ i)) = A.det := by
  rw [Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ (fun σ => ?_)
  change ((ε σ) * (ε τ)) * (∏ i, A (σ i) (τ i)) =
    (ε (σ * τ⁻¹)) * ∏ i, A ((σ * τ⁻¹) i) i
  have hsign : (ε (σ * τ⁻¹)) = (ε σ) * (ε τ) := by
    simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  have hprod : (∏ i, A (σ i) (τ i)) = ∏ i, A ((σ * τ⁻¹) i) i := by
    calc
      _ = ∏ i, A (σ (τ.symm i)) (τ (τ.symm i)) :=
        (Equiv.prod_comp τ.symm (fun i => A (σ i) (τ i))).symm
      _ = _ := by
        simp only [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [hsign, hprod]

theorem rankOne_parameter_binet {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {μ : Measure X} {f : RankOneFamily X Θ} (hf : RankOneIntegrable μ f)
    {k : ℕ} (z : Fin k → X) :
    Integrable (fun t => rankOneEvalProduct f t z) (Fredholm.tupleMeasure f.law k) ∧
      (∫ t, rankOneEvalProduct f t z ∂Fredholm.tupleMeasure f.law k) =
        (k.factorial : ℝ) * Fredholm.minor (rankOneKernel f) z := by
  let := hf.sigmaFinite_law
  let ν := Fredholm.tupleMeasure f.law k
  let cross (σ τ : Equiv.Perm (Fin k)) (i : Fin k) (θ : Θ) :=
    f.left θ (z (σ i)) * f.right θ (z (τ i))
  let summand (σ τ : Equiv.Perm (Fin k)) (t : Fin k → Θ) :=
    ((ε σ) * (ε τ)) * ∏ i, cross σ τ i (t i)
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => rankOneKernel f (z i) (z j)
  have heval : (fun t => rankOneEvalProduct f t z) = fun t => ∑ τ, ∑ σ, summand σ τ t := by
    funext t
    simp only [rankOneEvalProduct, rankOneEvalDet]
    rw [← Matrix.det_transpose (Matrix.of fun i j => f.left (t i) (z j)),
      ← Matrix.det_transpose (Matrix.of fun i j => f.right (t i) (z j))]
    simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [summand, cross]
    rw [Finset.prod_mul_distrib]
    ac_rfl
  have hs (σ τ : Equiv.Perm (Fin k)) : Integrable (summand σ τ) ν :=
    (Integrable.fintype_prod (fun i => hf.eval_integrable (z (σ i)) (z (τ i)))).const_mul _
  have ht (τ : Equiv.Perm (Fin k)) : Integrable (fun t => ∑ σ, summand σ τ t) ν :=
    integrable_finsetSum _ fun σ _ => hs σ τ
  change Integrable (fun t => rankOneEvalProduct f t z) ν ∧
    (∫ t, rankOneEvalProduct f t z ∂ν) = (k.factorial : ℝ) * A.det
  rw [heval]
  refine ⟨integrable_finsetSum _ fun τ _ => ht τ, ?_⟩
  have hval (σ τ : Equiv.Perm (Fin k)) :
      (∫ t, summand σ τ t ∂ν) = ((ε σ) * (ε τ)) * ∏ i, A (σ i) (τ i) := by
    dsimp only [summand, ν, Fredholm.tupleMeasure]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (cross σ τ)]
    rfl
  calc
    _ = ∑ τ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k), ∫ t, summand σ τ t ∂ν := by
      rw [integral_finsetSum _ (fun τ _ => ht τ)]
      exact Finset.sum_congr rfl (fun τ _ => integral_finsetSum _ (fun σ _ => hs σ τ))
    _ = ∑ τ : Equiv.Perm (Fin k), A.det := by
      simp only [hval, rankOne_relative_perm]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end KPZDirectedLandscape.KPZFixedPoint
