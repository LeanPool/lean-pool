/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173EulerProjectors
public import LeanPool.C173.C173JointCertificate
public import LeanPool.C173.C173ScalarExtractor
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The strong degree-three and degree-four projectors select the manuscript signatures. -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MvPolynomial C173CollectiveCommutator C173EulerProjectors

namespace C173ForceProjectors

variable {ι : Type*} [Fintype ι]

private def forceCubic (g : ι → ℝ) (i : ι) : Poly ι := C (g i) * X i ^ 3

private theorem fieldSignature_sum (g h : ι → ℝ) :
    C173.fieldSignature g h = ∑ i, forceCubic g i * C (h i) := by
  unfold C173.fieldSignature
  apply Finset.sum_congr rfl
  intro i _
  rw [forceCubic, mul_right_comm, ← map_mul, C_mul_X_pow_eq_monomial]

private theorem quarticSignature_sum (K : ι → ι → ℝ) (g : ι → ℝ) :
    C173.quarticSignature g K = ∑ i, forceCubic g i * C173.ScalarExtractor.coupling K i := by
  simp only [C173.quarticSignature, C173.ScalarExtractor.coupling, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [forceCubic, ← mul_assoc, mul_right_comm (C (g i)), ← map_mul,
    C_mul_X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]

private def potentialPart (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) (d : Fin 7) : Poly ι :=
  match d.val with
  | 0 => C ((4 * T)⁻¹) * (∑ i, C (h i) ^ 2) - C ((2 : ℝ)⁻¹) * C (∑ i, K i i)
  | 1 => C ((4 * T)⁻¹ * 2) * (∑ i, C (h i) * C173.ScalarExtractor.coupling K i)
  | 2 => C ((4 * T)⁻¹) * (∑ i, (C173.ScalarExtractor.coupling K i) ^ 2) -
      C ((2 : ℝ)⁻¹) * ∑ i, C (3 * g i) * X i ^ 2
  | 3 => C ((4 * T)⁻¹ * 2) * C173.fieldSignature g h
  | 4 => C ((4 * T)⁻¹ * 2) * C173.quarticSignature g K
  | 6 => C ((4 * T)⁻¹) * (∑ i, forceCubic g i ^ 2)
  | _ => 0

private theorem potentialPart_homogeneous (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ)
    (d : Fin 7) : (potentialPart T K g h d).IsHomogeneous d.val := by
  have hcoup (i : ι) : (C173.ScalarExtractor.coupling K i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  have hcubic (i : ι) : (forceCubic g i).IsHomogeneous 3 :=
    isHomogeneous_C_mul_X_pow _ _ _
  fin_cases d
  · exact ((IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_C ι (h i)).pow 2).C_mul _).sub
      ((isHomogeneous_C ι _).C_mul _)
  · exact (IsHomogeneous.sum _ _ _ fun i _ => (hcoup i).C_mul _).C_mul _
  · exact ((IsHomogeneous.sum _ _ _ fun i _ => (hcoup i).pow 2).C_mul _).sub
      ((IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X_pow _ _ _).C_mul _)
  · change (C ((4 * T)⁻¹ * 2) * C173.fieldSignature g h).IsHomogeneous 3
    rw [fieldSignature_sum]
    exact (IsHomogeneous.sum _ _ _ fun i _ => (hcubic i).mul (isHomogeneous_C ι _)).C_mul _
  · change (C ((4 * T)⁻¹ * 2) * C173.quarticSignature g K).IsHomogeneous 4
    rw [quarticSignature_sum]
    exact (IsHomogeneous.sum _ _ _ fun i _ => (hcubic i).mul (hcoup i)).C_mul _
  · exact isHomogeneous_zero ι ℝ 5
  · exact (IsHomogeneous.sum _ _ _ fun i _ => (hcubic i).pow 2).C_mul _

private theorem force_square_sum (K : ι → ι → ℝ) (g h : ι → ℝ) :
    (∑ i, (C173.ScalarExtractor.force K g h i) ^ 2) =
      (∑ i, C (h i) ^ 2) +
      C (2 : ℝ) * (∑ i, C (h i) * C173.ScalarExtractor.coupling K i) +
      (∑ i, (C173.ScalarExtractor.coupling K i) ^ 2) +
      C (2 : ℝ) * C173.fieldSignature g h +
      C (2 : ℝ) * C173.quarticSignature g K +
      (∑ i, forceCubic g i ^ 2) := by
  rw [fieldSignature_sum, quarticSignature_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [C173.ScalarExtractor.force, forceCubic, map_ofNat]
  ring

private theorem potential_decomposition (T : ℝ) (K : ι → ι → ℝ) (g h : ι → ℝ) :
    C173.ScalarExtractor.transformedPotential T K g h = ∑ d : Fin 7, potentialPart T K g h d := by
  rw [C173.ScalarExtractor.transformedPotential, force_square_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero,
    potentialPart, map_mul, map_ofNat]
  ring

private theorem projector_groundPart (T : ℝ) (hT : T ≠ 0)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (d : Fin 7) :
    projector T (C173.ScalarExtractor.transformedPotential T K g h) (d.val : ℤ)
      (groundOp T (C173.ScalarExtractor.transformedPotential T K g h)) =
      mulOp (potentialPart T K g h d) := by
  let U := C173.ScalarExtractor.transformedPotential T K g h
  let P := projector T U (d.val : ℤ)
  change P ((-T) • laplacian + mulOp U) = _
  have hlap : P laplacian = 0 := projector_laplacian T hT U (by omega)
  rw [map_add, map_smul, hlap, smul_zero, zero_add]
  have hS : mulOp U = ∑ e : Fin 7, mulOp (potentialPart T K g h e) := by
    change LinearMap.mul ℝ (Poly ι) U =
      ∑ e : Fin 7, LinearMap.mul ℝ (Poly ι) (potentialPart T K g h e)
    rw [show U = ∑ e : Fin 7, potentialPart T K g h e from potential_decomposition .., map_sum]
  rw [hS, map_sum]
  have hproj (e : Fin 7) : P (mulOp (potentialPart T K g h e)) =
      if (e.val : ℤ) = (d.val : ℤ) then mulOp (potentialPart T K g h e) else 0 := by
    have he : (e.val : ℤ) ∈ degrees := by fin_cases e <;> decide
    exact projector_multiplier T hT U _ _ he (potentialPart_homogeneous T K g h e)
  rw [Finset.sum_eq_single d]
  · exact (hproj d).trans (ite_eq_left rfl)
  · intro e _ hed
    have hne : (e.val : ℤ) ≠ (d.val : ℤ) := by
      intro hc
      exact hed (Fin.ext (by exact_mod_cast hc))
    rw [hproj, ite_eq_right hne]
  · simp

omit [Fintype ι] in
private theorem normalizeSignature (T : ℝ) (hT : T ≠ 0) (s : Poly ι) :
    (2 * T) • mulOp (C ((4 * T)⁻¹ * 2) * s) = mulOp s := by
  have hs : (2 * T) * ((4 * T)⁻¹ * 2) = 1 := by
    field_simp [hT]
    ring
  apply LinearMap.ext
  intro p
  change (2 * T) • ((C ((4 * T)⁻¹ * 2) * s) * p) = s * p
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  calc
    _ = (C (2 * T) * C ((4 * T)⁻¹ * 2)) * (s * p) := by ac_rfl
    _ = _ := by rw [← map_mul, hs, C_1, one_mul]

/-- The normalized degree-three projector of (A5) is the field multiplier in (16). -/
theorem project_fieldSignature (T : ℝ) (hT : T ≠ 0)
    (K : ι → ι → ℝ) (g h : ι → ℝ) :
    (2 * T) • projector T (C173.ScalarExtractor.transformedPotential T K g h) 3
      (groundOp T (C173.ScalarExtractor.transformedPotential T K g h)) =
      mulOp (C173.fieldSignature g h) := by
  rw [show (3 : ℤ) = ((3 : Fin 7).val : ℤ) from rfl, projector_groundPart T hT K g h (3 : Fin 7)]
  exact normalizeSignature T hT _

/-- The normalized degree-four projector of (A5) is the interaction multiplier in (16). -/
theorem project_quarticSignature (T : ℝ) (hT : T ≠ 0)
    (K : ι → ι → ℝ) (g h : ι → ℝ) :
    (2 * T) • projector T (C173.ScalarExtractor.transformedPotential T K g h) 4
      (groundOp T (C173.ScalarExtractor.transformedPotential T K g h)) =
      mulOp (C173.quarticSignature g K) := by
  rw [show (4 : ℤ) = ((4 : Fin 7).val : ℤ) from rfl, projector_groundPart T hT K g h (4 : Fin 7)]
  exact normalizeSignature T hT _

end C173ForceProjectors
