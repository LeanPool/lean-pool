/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.PhysicalHS

/-!
# Pullback of arithmetic means for classical-quantum outputs

The output congruence yields a pencil in the physical Hilbert–Schmidt coordinates,
whose inverse controls the overlap-loss comparison.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
namespace C149.PhysicalHS
variable {k : Type*} [Fintype k] [DecidableEq k]

omit [DecidableEq k] in
lemma lr_mul (P W U Z : Matrix (Q k) (Q k) ℂ) :
    lr P W * lr U Z = lr (P*U) (Z*W) := by
  simp only [lr,mul_kronecker_mul,transpose_mul]

omit [Fintype k] [DecidableEq k] in
lemma lr_conjTranspose (P W : Matrix (Q k) (Q k) ℂ) :
    (lr P W)ᴴ = lr Pᴴ Wᴴ := by
  simp only [lr,conjTranspose_kronecker,conjTranspose_transpose,transpose_conjTranspose]

/-- Actual congruence action on the whole Hilbert--Schmidt space. -/
def congruence (V : Matrix (Q k) (Q k) ℂ) : Matrix (HS k) (HS k) ℂ := lr V Vᴴ

omit [DecidableEq k] in
lemma congruence_action (V Z : Matrix (Q k) (Q k) ℂ) :
    congruence V *ᵥ vec Z = vec (V*Z*Vᴴ) := lr_action V Vᴴ Z

omit [Fintype k] [DecidableEq k] in
lemma congruence_adjoint (V : Matrix (Q k) (Q k) ℂ) :
    (congruence V)ᴴ = congruence Vᴴ := by
  simp [congruence,lr_conjTranspose]

lemma congruence_isUnit {V : Matrix (Q k) (Q k) ℂ} (hV : IsUnit V) :
    IsUnit (congruence V) := by
  exact ((Matrix.isUnit_transpose Vᴴ).mpr ((Matrix.isUnit_conjTranspose V).mpr hV)).kronecker hV

omit [DecidableEq k] in
lemma congruence_lr (V R S : Matrix (Q k) (Q k) ℂ) :
    congruence V * lr R S * (congruence V)ᴴ = lr (V*R*Vᴴ) (V*S*Vᴴ) := by
  rw [congruence_adjoint]
  simp only [congruence,lr_mul,conjTranspose_conjTranspose,mul_assoc]

/-- The actual pulled-back arithmetic mean before inversion. -/
def pulledArithmetic (R Ginv : Matrix (Q k) (Q k) ℂ) (t : ℝ) : Matrix (HS k) (HS k) ℂ :=
  (1-t) • lr R Ginv + t • lr Ginv R

lemma gram_inverse_conjugates {V : Matrix (Q k) (Q k) ℂ} (hV : IsUnit V) :
    V * (Vᴴ*V)⁻¹ * Vᴴ = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hV
  have hhd := (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_conjTranspose V).mpr hV)
  rw [Matrix.mul_inv_rev]
  simp only [← mul_assoc,Matrix.mul_nonsing_inv _ hd,one_mul,Matrix.nonsing_inv_mul _ hhd]

lemma arithmetic_congruence_factor {V : Matrix (Q k) (Q k) ℂ} (hV : IsUnit V)
    (R : Matrix (Q k) (Q k) ℂ) (t : ℝ) :
    arithmetic (V*R*Vᴴ) t =
      congruence V * pulledArithmetic R (Vᴴ*V)⁻¹ t * (congruence V)ᴴ := by
  simp only [pulledArithmetic,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    congruence_lr,gram_inverse_conjugates hV,arithmetic]

/-- Exact inverse-arithmetic-mean pullback through an invertible congruence. -/
theorem inverse_arithmetic_pullback {V : Matrix (Q k) (Q k) ℂ} (hV : IsUnit V)
    (R : Matrix (Q k) (Q k) ℂ) (t : ℝ) :
    (congruence V)ᴴ * (arithmetic (V*R*Vᴴ) t)⁻¹ * congruence V =
      (pulledArithmetic R (Vᴴ*V)⁻¹ t)⁻¹ := by
  have hP := congruence_isUnit hV
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hhd := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose (congruence V)).mpr hP)
  rw [arithmetic_congruence_factor hV,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp only [← mul_assoc,Matrix.mul_nonsing_inv _ hhd,one_mul,
    Matrix.nonsing_inv_mul_cancel_right _ _ hd]

/-- Gram matrix of a canonical pair of unit pure output vectors. -/
def cqGram (v : ℝ) : Matrix (Q k) (Q k) ℂ := 1 + v • flip

/-- Canonical pure-output pair: columns `(1,0)` and
`(v,sqrt(1-v²))`, tensored with the helper identity. -/
def cqVectors (v : ℝ) : Matrix (Q k) (Q k) ℂ :=
  fromBlocks 1 (v • 1) 0 (Real.sqrt (1-v^2) • 1)

omit [Fintype k] in
theorem cqGram_posDef [Finite k] {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) : (cqGram (k:=k) v).PosDef := by
  have hp := ((Matrix.PosDef.one (n:=Q k) (R:=ℂ)).smul (sub_pos.mpr hv1)).add_posSemidef
    (one_add_flip_posSemidef.smul hv)
  convert hp using 1
  simp only [cqGram,smul_add,sub_smul,one_smul]
  abel

theorem cqVectors_gram {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    (cqVectors (k:=k) v)ᴴ * cqVectors v = cqGram v := by
  have hv2 : 0 ≤ 1-v^2 := by nlinarith
  have hs : Real.sqrt (1-v^2) * Real.sqrt (1-v^2) = 1-v^2 := by
    simpa only [pow_two] using Real.sq_sqrt hv2
  simp only [cqVectors,fromBlocks_conjTranspose,conjTranspose_one,conjTranspose_zero,
    conjTranspose_smul,star_trivial,fromBlocks_multiply,mul_one,one_mul,mul_zero,zero_mul,
    add_zero,Matrix.mul_smul,smul_smul,hs]
  ext i j
  cases i <;> cases j <;> simp [cqGram,flip,Matrix.one_apply,pow_two,← add_smul]

theorem cq_congruence_reference (A B : Matrix k k ℂ) (v : ℝ) (hv2 : v ^ 2 ≤ 1) :
    cqVectors v * reference A B * (cqVectors v)ᴴ =
      fromBlocks (A+v^2 • B) ((v*Real.sqrt (1-v^2)) • B)
        ((v*Real.sqrt (1-v^2)) • B) ((1-v^2) • B) := by
  have hs : Real.sqrt (1-v^2) * Real.sqrt (1-v^2) = 1-v^2 := by
    simpa only [pow_two] using Real.sq_sqrt (sub_nonneg.mpr hv2)
  simp only [cqVectors,reference,fromBlocks_conjTranspose,conjTranspose_one,
    conjTranspose_zero,conjTranspose_smul,star_trivial,fromBlocks_multiply,
    mul_one,one_mul,mul_zero,zero_mul,add_zero,zero_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two,mul_comm]
  simpa only [pow_two] using congrArg
    (fun r : ℝ => fromBlocks (A+(v*v) • B) ((v*Real.sqrt (1-v*v)) • B)
      ((v*Real.sqrt (1-v*v)) • B) (r • B)) hs

theorem cqVectors_isUnit {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    IsUnit (cqVectors (k:=k) v) := by
  have hg : IsUnit ((cqVectors (k:=k) v)ᴴ * cqVectors v) := by
    rw [cqVectors_gram hv hv1]
    exact (cqGram_posDef hv hv1).isUnit
  exact (IsUnit.mul_iff.mp hg).2

theorem cqGram_inverse {v : ℝ} (hv2 : v ^ 2 < 1) :
    (cqGram (k:=k) v)⁻¹ = (1-v^2)⁻¹ • (1-v • flip) := by
  apply Matrix.inv_eq_right_inv
  rw [cqGram,Matrix.mul_smul]
  have he : ((1:Matrix (Q k) (Q k) ℂ)+v • flip) * (1-v • flip) = (1-v^2) • 1 := by
    simp only [add_mul,mul_sub,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      flip_square,smul_smul,pow_two,sub_smul,one_smul]
    abel
  rw [he,smul_smul,inv_mul_cancel₀ (sub_pos.mpr hv2).ne',one_smul]

omit [Fintype k] [DecidableEq k] in
lemma lr_add_left (P U W : Matrix (Q k) (Q k) ℂ) : lr (P+U) W = lr P W+lr U W := by
  simp only [lr,kronecker_add]
omit [Fintype k] [DecidableEq k] in
lemma lr_add_right (P U W : Matrix (Q k) (Q k) ℂ) : lr P (U+W) = lr P U+lr P W := by
  simp only [lr,transpose_add,add_kronecker]
omit [Fintype k] [DecidableEq k] in
lemma lr_smul_left (r : ℝ) (P W : Matrix (Q k) (Q k) ℂ) : lr (r • P) W = r • lr P W := by
  simp only [lr,kronecker_smul]
omit [Fintype k] [DecidableEq k] in
lemma lr_smul_right (r : ℝ) (P W : Matrix (Q k) (Q k) ℂ) : lr P (r • W) = r • lr P W := by
  simp only [lr,transpose_smul,smul_kronecker]

omit [Fintype k] [DecidableEq k] in
lemma lr_sub_left (P U W : Matrix (Q k) (Q k) ℂ) : lr (P-U) W = lr P W-lr U W := by
  ext i j
  simp [lr,kroneckerMap_apply,mul_sub]
omit [Fintype k] [DecidableEq k] in
lemma lr_sub_right (P U W : Matrix (Q k) (Q k) ℂ) : lr P (U-W) = lr P U-lr P W := by
  ext i j
  simp [lr,kroneckerMap_apply,sub_mul]

/-- The literal physical pencil from DRE23 Section 2. -/
def pencil (R : Matrix (Q k) (Q k) ℂ) (t v : ℝ) : Matrix (HS k) (HS k) ℂ :=
  arithmetic R t - v • cross R t

theorem pulledArithmetic_eq_pencil (R : Matrix (Q k) (Q k) ℂ) (t v : ℝ)
    (hv2 : v ^ 2 < 1) :
    pulledArithmetic R (cqGram v)⁻¹ t = (1-v^2)⁻¹ • pencil R t v := by
  rw [cqGram_inverse hv2]
  simp only [pulledArithmetic,pencil,arithmetic,cross,
    lr_smul_left,lr_smul_right,lr_sub_left,lr_sub_right,smul_sub,smul_smul,smul_add]
  module

omit [Fintype k] in
theorem pencil_posDef [Finite k] {R : Matrix (Q k) (Q k) ℂ} (hR : R.PosDef)
    {t v : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hv : 0 ≤ v) (hv1 : v < 1) :
    (pencil R t v).PosDef := by
  have hp := ((arithmetic_posDef hR ht ht1).smul (sub_pos.mpr hv1)).add_posSemidef
    ((arithmetic_sub_cross_posSemidef hR.posSemidef ht ht1).smul hv)
  convert hp using 1
  simp only [pencil,sub_smul,one_smul,smul_sub]
  abel

lemma inv_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) {r : ℝ} (hr : r ≠ 0) :
    (r • M)⁻¹ = r⁻¹ • M⁻¹ := by
  apply Matrix.inv_eq_left_inv
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_inv_cancel₀ hr,one_smul,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hM)]

/-- Actual CQ congruence inverse-mean pullback, with no assumed metric identity. -/
theorem cq_inverse_arithmetic_pullback {R : Matrix (Q k) (Q k) ℂ} (hR : R.PosDef)
    {t v : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hv : 0 ≤ v) (hv1 : v < 1) :
    (congruence (cqVectors v))ᴴ *
      (arithmetic (cqVectors v*R*(cqVectors v)ᴴ) t)⁻¹ * congruence (cqVectors v) =
      (1-v^2) • (pencil R t v)⁻¹ := by
  have hv2 : v^2 < 1 := by nlinarith
  rw [inverse_arithmetic_pullback (cqVectors_isUnit hv hv1),cqVectors_gram hv hv1,
    pulledArithmetic_eq_pencil R t v hv2,
    inv_real_smul (pencil_posDef hR ht ht1 hv hv1).isUnit (inv_ne_zero (sub_pos.mpr hv2).ne'),
    inv_inv]

omit [Fintype k] in
/-- The physical pencil in the actual diagonal/off-diagonal coordinates. -/
theorem pencil_coordinates {A B : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t v : ℝ) :
    OverlapLoss.overlapBlock v (diagonalBlock A B t) (offBlock A B t) (coupling A B t) =
      (pencil (reference A B) t v).submatrix coordinates coordinates := by
  have hR : (reference A B).IsHermitian := by
    change (reference A B)ᴴ = reference A B
    rw [reference,fromBlocks_conjTranspose,hA,hB,conjTranspose_zero]
  have hC := cross_isHermitian hR t
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · change arithmetic (reference A B) t (diagonalCoordinate i) (diagonalCoordinate j) =
      arithmetic (reference A B) t (diagonalCoordinate i) (diagonalCoordinate j) -
        v • cross (reference A B) t (diagonalCoordinate i) (diagonalCoordinate j)
    rw [(cross_interchanges A B t i j).1,smul_zero,sub_zero]
  · change -(v • cross (reference A B) t (diagonalCoordinate i) (offCoordinate j)) =
      arithmetic (reference A B) t (diagonalCoordinate i) (offCoordinate j) -
        v • cross (reference A B) t (diagonalCoordinate i) (offCoordinate j)
    rw [(arithmetic_preserves A B t i j).1,zero_sub]
  · change -(v • star (cross (reference A B) t (diagonalCoordinate j) (offCoordinate i))) =
      arithmetic (reference A B) t (offCoordinate i) (diagonalCoordinate j) -
        v • cross (reference A B) t (offCoordinate i) (diagonalCoordinate j)
    rw [hC.apply,(arithmetic_preserves A B t i j).2,zero_sub]
  · change arithmetic (reference A B) t (offCoordinate i) (offCoordinate j) =
      arithmetic (reference A B) t (offCoordinate i) (offCoordinate j) -
        v • cross (reference A B) t (offCoordinate i) (offCoordinate j)
    rw [(cross_interchanges A B t i j).2,smul_zero,sub_zero]

theorem pencil_inverse_diagonal {A B : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t v : ℝ) :
    ((OverlapLoss.overlapBlock v (diagonalBlock A B t)
        (offBlock A B t) (coupling A B t))⁻¹).toBlocks₁₁ =
      ((pencil (reference A B) t v)⁻¹).submatrix diagonalCoordinate diagonalCoordinate := by
  rw [pencil_coordinates hA hB,inv_submatrix_equiv]
  rfl

/-- Actual pulled-back inverse arithmetic mean, restricted to pinched tangents. -/
def cqDiagonalOutput (A B : Matrix k k ℂ) (t v : ℝ) : Matrix (DO k) (DO k) ℂ :=
  ((congruence (cqVectors v))ᴴ *
    (arithmetic (cqVectors v * reference A B * (cqVectors v)ᴴ) t)⁻¹ *
      congruence (cqVectors v)).submatrix diagonalCoordinate diagonalCoordinate

theorem cqDiagonalOutput_eq {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t v : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hv : 0 ≤ v) (hv1 : v < 1) :
    cqDiagonalOutput A B t v = (1-v^2) •
      ((OverlapLoss.overlapBlock v (diagonalBlock A B t)
        (offBlock A B t) (coupling A B t))⁻¹).toBlocks₁₁ := by
  rw [cqDiagonalOutput,cq_inverse_arithmetic_pullback (reference_posDef hA hB) ht ht1 hv hv1,
    pencil_inverse_diagonal hA.isHermitian hB.isHermitian]
  rfl

/-- Complete pointwise DRE23 overlap loss comparison for actual CQ outputs.
This is a comparison of arithmetic-resolvent operators, before integration. -/
theorem cq_overlap_loss_comparison {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {c v : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1) :
    (c^2*(1-v^2)/(v^2*(1-c^2))) •
      ((diagonalBlock A B t)⁻¹-cqDiagonalOutput A B t v) ≤
      (diagonalBlock A B t)⁻¹-cqDiagonalOutput A B t c := by
  rw [cqDiagonalOutput_eq hA hB ht ht1 (le_trans hc.le hcv) hv,
    cqDiagonalOutput_eq hA hB ht ht1 hc.le (lt_of_le_of_lt hcv hv)]
  exact physical_overlap_loss_comparison hA hB ht ht1 hc hcv hv

theorem input_inverse_diagonal {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ((arithmetic (reference A B) t)⁻¹).submatrix diagonalCoordinate diagonalCoordinate =
      (diagonalBlock A B t)⁻¹ := by
  have hD := diagonalBlock_posDef hA hB ht ht1
  have hE := offBlock_posDef hA hB ht ht1
  have hi := OverlapLoss.block_inverse_diagonal hE.isUnit (0 : Matrix (DO k) (DO k) ℂ)
    (D := diagonalBlock A B t) (by simpa using hD.isUnit)
  calc
    _ = ((OverlapLoss.overlapBlock 0 (diagonalBlock A B t) (offBlock A B t)
          (coupling A B t))⁻¹).toBlocks₁₁ := by
      simpa [pencil] using (pencil_inverse_diagonal hA.isHermitian hB.isHermitian t 0).symm
    _ = _ := by simpa [OverlapLoss.overlapBlock] using hi

omit [Fintype k] [DecidableEq k] in
theorem pinched_vec_diagonal (Y W : Matrix k k ℂ) :
    (fun i => vec (reference Y W) (diagonalCoordinate i)) = Sum.elim (vec Y) (vec W) := by
  funext i
  rcases i with ⟨c,r⟩|⟨c,r⟩ <;> rfl

omit [Fintype k] [DecidableEq k] in
theorem pinched_vec_off (Y W : Matrix k k ℂ) :
    (fun i => vec (reference Y W) (offCoordinate i)) = 0 := by
  funext i
  rcases i with ⟨c,r⟩|⟨c,r⟩ <;> rfl

/-- The source's pointwise overlap comparison, with both input and output
operators literal inverse arithmetic means on the physical Hilbert--Schmidt space. -/
theorem physical_cq_resolvent_loss_comparison {A B : Matrix k k ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {c v : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1) :
    (c^2*(1-v^2)/(v^2*(1-c^2))) •
      (((arithmetic (reference A B) t)⁻¹).submatrix diagonalCoordinate diagonalCoordinate -
        cqDiagonalOutput A B t v) ≤
      ((arithmetic (reference A B) t)⁻¹).submatrix diagonalCoordinate diagonalCoordinate -
        cqDiagonalOutput A B t c := by
  rw [input_inverse_diagonal hA hB ht ht1]
  exact cq_overlap_loss_comparison hA hB ht ht1 hc hcv hv


end C149.PhysicalHS
