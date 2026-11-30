/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ProductPhysicalLower
public import LeanPool.C149.C149CommutingPhysicalUpper

/-!
Label-diagonal product inputs and their commuting comparison matrices.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace C149.CommutingProductWitness
open C149.DRE41.PhysicalWitness C149.DRE41.InputUmegaki
open C149.DRE41.ExactInputCalibration C149.DRE44.ProductPhysicalLower
open C149.DRE44.QubitPhysicalProfileLower C149.CommutingPhysicalUpper
open C003B.QuantumEntropy C149.DRE41.FixedOutputUmegaki
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Explicit classical-label block form of the attaining inputs. -/
def LabelDiagonal (P : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) : Prop :=
  ∀ (b b' : Fin 2) (i j : H), b≠b' → P (b,i) (b',j)=0

omit [Fintype H] [DecidableEq H] [Nonempty H] in
lemma blockState_labelDiagonal (A B : Matrix H H ℂ) :
    LabelDiagonal (toProfileMatrix (blockState A B)) := by
  intro b b' i j h
  fin_cases b <;> fin_cases b' <;>
    simp_all [toProfileMatrix,labelCoordinates,blockState]

omit [DecidableEq H] [Nonempty H] in
lemma comparisonState_commute (tau C0 : Matrix H H ℂ) (T : ℝ)
    (hc : Commute C0 tau) :
    ∀ b : Fin 2, Commute (C149.PhysicalHS.physicalLabelBlock
      (toProfileMatrix (comparisonState tau C0 T)) b) tau := by
  intro b
  fin_cases b
  · change Commute (regularizedBlock tau C0 (comparisonNoise T)) tau
    exact (hc.smul_left _).add_left ((Commute.refl tau).smul_left _)
  · change Commute (regularizedBlock tau (tau-C0) (comparisonNoise T)) tau
    exact (((Commute.refl tau).sub_left hc).smul_left _).add_left
      ((Commute.refl tau).smul_left _)

omit [Nonempty H] in
/-- Constant full-frame raw rates in the existing DRE41 construction produce
helper-commuting physical blocks, including the source inverse-Gram factors. -/
theorem full_empty_physicalBlock_commute (tau : Matrix H H ℂ) (htau : tau.PosDef)
    (g h T : ℝ) :
    Commute (physicalBlock (CFC.sqrt tau) (1 : Matrix H H ℂ)
      (0 : Matrix H (Fin 0) ℂ) (scaledRates h (fun _ => g))
        (scaledRates h (fun _ => 1)) T) tau := by
  let S := CFC.sqrt tau
  have hS : S.IsHermitian := (CFC.sqrt_nonneg tau).posSemidef.isHermitian
  have hSS : S*S=tau := by simpa only [pow_two] using CFC.sq_sqrt tau htau.posSemidef.nonneg
  have hSt : Commute S tau := by
    change S * tau = tau * S
    rw [←hSS]
    exact (Matrix.mul_assoc S S S).symm
  have hG : C149.DRE41.PhysicalWitness.gram S=tau := by simp only
    [C149.DRE41.PhysicalWitness.gram,hS.eq,hSS]
  have hIt : Commute tau⁻¹ tau := by
    change tau⁻¹ * tau = tau * tau⁻¹
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp htau.isUnit),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp htau.isUnit)]
  have hD : diagonal (fun _ : H => (Real.exp (-T*(h*g)) : ℂ))=
      Real.exp (-T*(h*g)) • (1 : Matrix H H ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hl : Commute (low S (fun _ => Real.exp (-T*(h*g)))) tau := by
    unfold low
    rw [hG,hD,hS.eq]
    exact hSt.mul_left ((hIt.mul_left ((Commute.one_left tau).smul_left _)).mul_left
      hIt) |>.mul_left hSt
  have hp : Commute (projection S) tau := by
    unfold projection
    rw [hG]
    exact (hSt.mul_left hIt).mul_left (by simpa only [hS.eq] using hSt)
  have he : Commute (referenceEffect S (0 : Matrix H (Fin 0) ℂ)
      (fun _ => Real.exp (-T*(h*g))) (fun _ => Real.exp (-T*h))) tau := by
    have hre : referenceEffect S (0 : Matrix H (Fin 0) ℂ)
        (fun _ => Real.exp (-T*(h*g))) (fun _ => Real.exp (-T*h))=
        low S (fun _ => Real.exp (-T*(h*g)))+(1/2:ℝ) • (1-projection S) := by
      simp [referenceEffect,high,remainder,projection,C149.DRE41.PhysicalWitness.gram]
    rw [hre]
    exact hl.add_left (((Commute.one_left tau).sub_left hp).smul_left _)
  change Commute (S*referenceEffect (S*1) (S*0)
    (fun j => Real.exp (-T*scaledRates h (fun _ => g) j))
    (fun j => Real.exp (-T*scaledRates h (fun _ => 1) j))*S) tau
  simp only [Matrix.mul_zero,scaledRates,mul_one]
  exact (hSt.mul_left he).mul_left hSt

omit [Nonempty H] in
/-- The exact-input product path satisfies all four printed physical
commutator restrictions. Both matrices are explicitly label diagonal. -/
theorem product_path_commuting (tau : Matrix H H ℂ) (htau : tau.PosDef)
    (xi alpha h T : ℝ) :
    HelperCommuting tau (toProfileMatrix (comparisonState tau tau T))
      (toProfileMatrix (productReference tau xi alpha h T)) ∧
    LabelDiagonal (toProfileMatrix (comparisonState tau tau T)) ∧
    LabelDiagonal (toProfileMatrix (productReference tau xi alpha h T)) := by
  have hblock := full_empty_physicalBlock_commute tau htau xi h T
  have hblock' : Commute (physicalBlock (CFC.sqrt tau) (1 : Matrix H H ℂ)
      (0 : Matrix H (Fin 0) ℂ) (scaledRates h (fun _ => xi))
        (scaledRates h (fun _ => alpha)) T) tau := by
    convert hblock using 1
    congr 4
    funext j
    exact Fin.elim0 j
  refine ⟨⟨comparisonState_commute tau tau T (Commute.refl tau),?_⟩,?_,?_⟩
  · intro b
    fin_cases b
    · exact hblock'
    · exact (Commute.refl tau).sub_left hblock'
  · exact blockState_labelDiagonal _ _
  · exact blockState_labelDiagonal _ _

end C149.CommutingProductWitness
