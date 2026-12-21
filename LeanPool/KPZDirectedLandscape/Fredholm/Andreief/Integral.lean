/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

-- Adapted from cjanjigi/KPZ (Chris Janjigian), PathLaws/Measure/Andreief.lean at commit 83ea996
-- (statement only; the proof is independent).
module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Andréief's integration formula

The proof follows the determinant expansion and coordinatewise integration in
Forrester, arXiv:1806.10411v1, (1.7) and §2.2. Expanding both determinants allows
each coordinate factor to be treated as a single cross product.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : _)

-- With the second permutation fixed, the change to the relative permutation
-- gives exactly the Leibniz expansion of the matrix of cross integrals.
private theorem andreief_sum_relative_perm {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (τ : Equiv.Perm (Fin k)) :
    (∑ σ : Equiv.Perm (Fin k), ((ε σ) * (ε τ)) * ∏ i, M (σ i) (τ i)) = M.det := by
  rw [Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ (fun σ => ?_)
  change ((ε σ) * (ε τ)) * (∏ i, M (σ i) (τ i)) =
    (ε (σ * τ⁻¹)) * ∏ i, M ((σ * τ⁻¹) i) i
  have hsign : (ε (σ * τ⁻¹) : R) = (ε σ) * (ε τ) := by
    simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  have hprod : (∏ i, M (σ i) (τ i)) = ∏ i, M ((σ * τ⁻¹) i) i := by
    calc
      _ = ∏ i, M (σ (τ.symm i)) (τ (τ.symm i)) :=
        (Equiv.prod_comp τ.symm (fun i => M (σ i) (τ i))).symm
      _ = _ := by
        simp only [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [hsign, hprod]

/-- The integral of the product of two determinants is the factorial times the
determinant of the cross integrals. Cross integrability suffices for both integrals. -/
theorem integral_det_mul_eq_factorial_mul_det_integral {X 𝕜 : Type*} [MeasurableSpace X]
    [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ] {k : ℕ} (f g : Fin k → X → 𝕜)
    (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    let d := fun z : Fin k → X =>
      (Matrix.of fun i j => f i (z j)).det * (Matrix.of fun i j => g j (z i)).det
    let μk := Measure.pi (fun _ : Fin k => μ)
    Integrable d μk ∧
      (∫ z, d z ∂μk) = (k.factorial : 𝕜) * (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det := by
  intro d μk
  let cross (σ τ : Equiv.Perm (Fin k)) (i : Fin k) (x : X) := f (σ i) x * g (τ i) x
  let term (σ τ : Equiv.Perm (Fin k)) (z : Fin k → X) : 𝕜 :=
    ((ε σ) * (ε τ)) * ∏ i, cross σ τ i (z i)
  let M : Matrix (Fin k) (Fin k) 𝕜 := Matrix.of fun i j => ∫ x, f i x * g j x ∂μ
  have hd : d = fun z => ∑ τ, ∑ σ, term σ τ z := by
    funext z
    dsimp only [d]
    rw [← Matrix.det_transpose (Matrix.of fun i j => g j (z i))]
    simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    dsimp only [term, cross]
    rw [Finset.prod_mul_distrib]
    ac_rfl
  have hprod (σ τ : Equiv.Perm (Fin k)) :
      Integrable (fun z => ∏ i, cross σ τ i (z i)) μk :=
    Integrable.fintype_prod (fun i => hfg (σ i) (τ i))
  have hterm (σ τ : Equiv.Perm (Fin k)) : Integrable (term σ τ) μk :=
    (hprod σ τ).const_mul ((ε σ) * (ε τ))
  have hsum (τ : Equiv.Perm (Fin k)) : Integrable (fun z => ∑ σ, term σ τ z) μk :=
    integrable_finsetSum _ (fun σ _ => hterm σ τ)
  rw [hd]
  refine ⟨integrable_finsetSum _ (fun τ _ => hsum τ), ?_⟩
  change _ = (k.factorial : 𝕜) * M.det
  have hval (σ τ : Equiv.Perm (Fin k)) :
      (∫ z, term σ τ z ∂μk) = ((ε σ) * (ε τ)) * ∏ i, M (σ i) (τ i) := by
    dsimp only [term]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (cross σ τ)]
    rfl
  calc
    _ = ∑ τ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k), ∫ z, term σ τ z ∂μk := by
      rw [integral_finsetSum _ (fun τ _ => hsum τ)]
      exact Finset.sum_congr rfl (fun τ _ => integral_finsetSum _ (fun σ _ => hterm σ τ))
    _ = ∑ τ : Equiv.Perm (Fin k), M.det := by
      simp only [hval, andreief_sum_relative_perm]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end KPZDirectedLandscape.Fredholm

end
