/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.CQUmegakiLoss

/-!
# Bounds for inverse arithmetic means under congruence

Gram-matrix bounds control the inverse arithmetic mean on the Hilbert–Schmidt space.
The comparisons use matrix positivity and inversion in the matrix order.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
namespace C149.PhysicalHS
open C003B C003B.ArithmeticResolvent C003B.UmegakiHessian
variable {k : Type*} [Fintype k] [DecidableEq k]

lemma inverse_order {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using
    CStarAlgebra.ringInverse_le_ringInverse hAB hA.isStrictlyPositive

omit [Fintype k] [DecidableEq k] in
lemma lr_posSemidef {R G : Matrix (Q k) (Q k) ℂ}
    (hR : R.PosSemidef) (hG : G.PosSemidef) : (lr R G).PosSemidef :=
  hG.transpose.kronecker hR

omit [Fintype k] [DecidableEq k] in
lemma pulledArithmetic_posDef {R G : Matrix (Q k) (Q k) ℂ}
    (hR : R.PosDef) (hG : G.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (pulledArithmetic R G t).PosDef := by
  have hL : (lr R G).PosDef := hG.transpose.kronecker hR
  have hRt : (lr G R).PosDef := hR.transpose.kronecker hG
  by_cases hz : t = 0
  · simpa [pulledArithmetic, hz] using hL
  · exact Matrix.PosDef.posSemidef_add (hL.posSemidef.smul (sub_nonneg.mpr ht.2))
      (hRt.smul (lt_of_le_of_ne ht.1 (Ne.symm hz)))

omit [Fintype k] in
/-- The source's arithmetic order is proved from actual positive left/right
multiplication superoperators, without any commutation of R and G. -/
theorem pulledArithmetic_order {R G : Matrix (Q k) (Q k) ℂ}
    (hR : R.PosSemidef) {a b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hlo : a • (1 : Matrix (Q k) (Q k) ℂ) ≤ G)
    (hhi : G ≤ b • (1 : Matrix (Q k) (Q k) ℂ)) :
    a • arithmetic R t ≤ pulledArithmetic R G t ∧
      pulledArithmetic R G t ≤ b • arithmetic R t := by
  constructor
  · apply Matrix.le_iff.mpr
    have hg := Matrix.le_iff.mp hlo
    have hp := ((lr_posSemidef hR hg).smul (sub_nonneg.mpr ht.2)).add
      ((lr_posSemidef hg hR).smul ht.1)
    convert hp using 1
    simp only [pulledArithmetic, arithmetic, lr_sub_left, lr_sub_right,
      lr_smul_left, lr_smul_right, smul_sub, smul_smul, smul_add]
    module
  · apply Matrix.le_iff.mpr
    have hg := Matrix.le_iff.mp hhi
    have hp := ((lr_posSemidef hR hg).smul (sub_nonneg.mpr ht.2)).add
      ((lr_posSemidef hg hR).smul ht.1)
    convert hp using 1
    simp only [pulledArithmetic, arithmetic, lr_sub_left, lr_sub_right,
      lr_smul_left, lr_smul_right, smul_sub, smul_smul, smul_add]
    module

lemma gram_posDef {V : Matrix (Q k) (Q k) ℂ} (hV : IsUnit V) :
    (Vᴴ * V).PosDef := by
  simpa only [mul_one, star_eq_conjTranspose] using hV.posDef_star_left_conjugate_iff.mpr
    (Matrix.PosDef.one : (1 : Matrix (Q k) (Q k) ℂ).PosDef)

/-- Inverse bounds on the literal Gram matrix. -/
theorem inverse_gram_bounds {V : Matrix (Q k) (Q k) ℂ} (hV : IsUnit V)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlo : m • (1 : Matrix (Q k) (Q k) ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ M • (1 : Matrix (Q k) (Q k) ℂ)) :
    M⁻¹ • (1 : Matrix (Q k) (Q k) ℂ) ≤ (Vᴴ * V)⁻¹ ∧
      (Vᴴ * V)⁻¹ ≤ m⁻¹ • (1 : Matrix (Q k) (Q k) ℂ) := by
  constructor
  · simpa only [inv_real_smul isUnit_one hM.ne', inv_one] using
      inverse_order (gram_posDef hV) hhi
  · simpa only [inv_real_smul isUnit_one hm.ne', inv_one] using
      inverse_order (Matrix.PosDef.one.smul hm) hlo

/-- Bounded congruence comparison for the actual HS inverse arithmetic map.
For positive S, the Gram hypotheses are exactly m I ≤ S² ≤ M I. -/
theorem bounded_inverse_arithmetic_pullback {R V : Matrix (Q k) (Q k) ℂ}
    (hR : R.PosDef) (hV : IsUnit V) {m M t : ℝ}
    (hm : 0 < m) (hM : 0 < M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hlo : m • (1 : Matrix (Q k) (Q k) ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ M • (1 : Matrix (Q k) (Q k) ℂ)) :
    m • (arithmetic R t)⁻¹ ≤
      (congruence V)ᴴ*(arithmetic (V*R*Vᴴ) t)⁻¹*congruence V ∧
    (congruence V)ᴴ*(arithmetic (V*R*Vᴴ) t)⁻¹*congruence V ≤
      M • (arithmetic R t)⁻¹ := by
  rw [inverse_arithmetic_pullback hV]
  have hA := arithmetic_posDef hR ht.1 ht.2
  have hP := pulledArithmetic_posDef hR (gram_posDef hV).inv ht
  obtain ⟨hglo,hghi⟩ := inverse_gram_bounds hV hm hM hlo hhi
  obtain ⟨hplo,hphi⟩ := pulledArithmetic_order hR.posSemidef ht hglo hghi
  constructor
  · simpa only [inv_real_smul hA.isUnit (inv_ne_zero hm.ne'), inv_inv] using
      inverse_order hP hphi
  · simpa only [inv_real_smul hA.isUnit (inv_ne_zero hM.ne'), inv_inv] using
      inverse_order (hA.smul (inv_pos.mpr hM)) hplo

end C149.PhysicalHS
