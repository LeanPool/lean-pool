/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic

/-!
# Schur overlap operators and their resolvent loss
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.OverlapLoss

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The actual inverse positive square root used to whiten the diagonal block. -/
def whitener (D : Matrix n n ℂ) : Matrix n n ℂ := (CFC.sqrt D)⁻¹

/-- The normalized Schur operator. It is independent of the overlap parameter. -/
def schurOperator (D : Matrix n n ℂ) (E : Matrix m m ℂ) (X : Matrix n m ℂ) :
    Matrix n n ℂ := whitener D * (X * E⁻¹ * Xᴴ) * (whitener D)ᴴ

lemma whitener_normalizes {D : Matrix n n ℂ} (hD : D.PosDef) :
    whitener D * D * (whitener D)ᴴ = 1 := by
  have hs : (CFC.sqrt D).PosSemidef := (CFC.sqrt_nonneg D).posSemidef
  have hsq : CFC.sqrt D * CFC.sqrt D = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt D) := (IsUnit.mul_iff.mp (hsq.symm ▸ hD.isUnit)).1
  have hud : IsUnit (CFC.sqrt D).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hi : (whitener D)ᴴ = whitener D := hs.inv.isHermitian
  rw [hi]
  change (CFC.sqrt D)⁻¹ * D * (CFC.sqrt D)⁻¹ = 1
  calc
    _ = (CFC.sqrt D)⁻¹ * (CFC.sqrt D * CFC.sqrt D) * (CFC.sqrt D)⁻¹ := by rw [hsq]
    _ = 1 := by simp only [← mul_assoc, Matrix.nonsing_inv_mul _ hud, one_mul,
      Matrix.mul_nonsing_inv _ hud]

/-- A positive block reference gives the crucial contraction bound, rather than
assuming it for the spectral argument. One positive sign is enough: the other
sign is obtained by changing the sign of the second block coordinate. -/
theorem schurOperator_pos_contraction {D : Matrix n n ℂ} {E : Matrix m m ℂ}
    (hD : D.PosDef) (hE : E.PosDef) (X : Matrix n m ℂ)
    (hblock : (fromBlocks D X Xᴴ E).PosSemidef) :
    0 ≤ schurOperator D E X ∧ schurOperator D E X ≤ 1 := by
  let := hE.isUnit.invertible
  have hS : (D - X * E⁻¹ * Xᴴ).PosSemidef :=
    (PosDef.fromBlocks₂₂ D X hE).mp hblock
  constructor
  · exact ((hE.inv.posSemidef.mul_mul_conjTranspose_same X).mul_mul_conjTranspose_same
      (whitener D)).nonneg
  · have hw := hS.mul_mul_conjTranspose_same (whitener D)
    rw [mul_sub, sub_mul, whitener_normalizes hD] at hw
    exact hw

/-- Resolvent loss at squared overlap `a`. Physical use requires `0 ≤ a < 1`. -/
def loss (a : ℝ) (T : Matrix n n ℂ) : Matrix n n ℂ :=
  a • ((1 - T) * (1 - a • T)⁻¹)

/-- Scalar resolvent loss at squared overlap `a` and spectral coordinate `x`. -/
def lossScalar (a x : ℝ) : ℝ := a * (1 - x) / (1 - a * x)

lemma denominator_pos {a x : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hx : x ≤ 1) :
    0 < 1 - a * x := by nlinarith [mul_le_mul_of_nonneg_left hx ha]

lemma lossScalar_nonneg {a x : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hx : x ≤ 1) : 0 ≤ lossScalar a x := by
  exact div_nonneg (mul_nonneg ha (sub_nonneg.mpr hx)) (denominator_pos ha ha1 hx).le

/-- The scalar comparison uses squared overlaps `a=c²` and `b=v²`. -/
lemma lossScalar_comparison {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (a * (1 - b) / (b * (1 - a))) * lossScalar b x ≤ lossScalar a x := by
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have ha1 : a < 1 := lt_of_le_of_lt hab hb
  have hda := denominator_pos ha.le ha1 hx1
  have hdb := denominator_pos hb0.le hb hx1
  have hid : lossScalar a x - (a * (1 - b) / (b * (1 - a))) * lossScalar b x =
      a * (b-a) * (1-x)^2 / ((1-a) * (1-a*x) * (1-b*x)) := by
    unfold lossScalar
    field_simp [hb0.ne', (sub_pos.mpr ha1).ne', hda.ne', hdb.ne',
      show 1-x*b ≠ 0 by nlinarith [hdb], show 1-x*a ≠ 0 by nlinarith [hda]]
    ring
  have hd : 0 ≤ a * (b-a) * (1-x)^2 / ((1-a) * (1-a*x) * (1-b*x)) :=
    div_nonneg (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hab)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (sub_pos.mpr ha1).le hda.le) hdb.le)
  rw [← hid] at hd
  linarith

lemma spectrum_mem_unit_interval {T : Matrix n n ℂ} (h0 : 0 ≤ T) (h1 : T ≤ 1)
    {x : ℝ} (hx : x ∈ spectrum ℝ T) : 0 ≤ x ∧ x ≤ 1 := by
  exact ⟨spectrum_nonneg_of_nonneg h0 hx,
    (CFC.le_one_iff T h0.posSemidef.isHermitian.isSelfAdjoint).mp h1 x hx⟩

/-- The literal nonsingular matrix inverse agrees with the spectral resolvent. -/
theorem resolvent_eq_cfc {T : Matrix n n ℂ} (h0 : 0 ≤ T) (h1 : T ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    (1 - a • T)⁻¹ = cfc (fun x : ℝ => (1-a*x)⁻¹) T := by
  have hT := h0.posSemidef.isHermitian.isSelfAdjoint
  have hc : cfc (fun x : ℝ => 1-a*x) T = 1-a • T := by
    rw [cfc_sub _ _ T (T.finite_real_spectrum.continuousOn _)
      (T.finite_real_spectrum.continuousOn _), cfc_const_one ℝ T hT,
      cfc_const_mul_id a T hT]
  rw [cfc_inv (fun x : ℝ => 1-a*x) T
    (fun x hx => (denominator_pos ha ha1 (spectrum_mem_unit_interval h0 h1 hx).2).ne')
    (T.finite_real_spectrum.continuousOn _) hT, hc,
    ← Matrix.nonsing_inv_eq_ringInverse]

/-- The source's loss is actual finite complex-matrix functional calculus,
not an assumed entropy comparison or a scalar model standing in for matrices. -/
theorem loss_eq_cfc {T : Matrix n n ℂ} (h0 : 0 ≤ T) (h1 : T ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : loss a T = cfc (lossScalar a) T := by
  have hT := h0.posSemidef.isHermitian.isSelfAdjoint
  have hc : cfc (fun x : ℝ => 1-x) T = 1-T := by
    rw [cfc_sub _ _ T (T.finite_real_spectrum.continuousOn _)
      (T.finite_real_spectrum.continuousOn _), cfc_const_one ℝ T hT, cfc_id' ℝ T hT]
  unfold lossScalar
  simp_rw [div_eq_mul_inv, mul_assoc]
  rw [cfc_const_mul a _ T (T.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ T (T.finite_real_spectrum.continuousOn _)
      (T.finite_real_spectrum.continuousOn _), hc, ← resolvent_eq_cfc h0 h1 ha ha1]
  rfl

theorem loss_nonneg {T : Matrix n n ℂ} (h0 : 0 ≤ T) (h1 : T ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : 0 ≤ loss a T := by
  rw [loss_eq_cfc h0 h1 ha ha1]
  exact cfc_nonneg (fun x hx => lossScalar_nonneg ha ha1
    (spectrum_mem_unit_interval h0 h1 hx).2)

/-- Exact finite-operator overlap-loss comparison. `a` and `b` are squared
overlaps; it covers all finite dimensions and noncommuting original blocks. -/
theorem loss_comparison {T : Matrix n n ℂ} (h0 : 0 ≤ T) (h1 : T ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (a*(1-b)/(b*(1-a))) • loss b T ≤ loss a T := by
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have ha1 : a < 1 := lt_of_le_of_lt hab hb
  rw [loss_eq_cfc h0 h1 ha.le ha1, loss_eq_cfc h0 h1 hb0.le hb,
    ← cfc_const_mul _ _ T (T.finite_real_spectrum.continuousOn _)]
  apply (cfc_le_iff _ _ T (T.finite_real_spectrum.continuousOn _)
    (T.finite_real_spectrum.continuousOn _) h0.posSemidef.isHermitian.isSelfAdjoint).mpr
  intro x hx
  obtain ⟨hx0, hx1⟩ := spectrum_mem_unit_interval h0 h1 hx
  exact lossScalar_comparison ha hab hb hx0 hx1

/-- This join derives the spectral operator's full positivity/contraction
premise from positive blocks before applying the functional-calculus theorem. -/
theorem positive_block_loss_comparison {D : Matrix n n ℂ} {E : Matrix m m ℂ}
    (hD : D.PosDef) (hE : E.PosDef) (X : Matrix n m ℂ)
    (hblock : (fromBlocks D X Xᴴ E).PosSemidef)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    0 ≤ schurOperator D E X ∧ schurOperator D E X ≤ 1 ∧
    0 ≤ loss a (schurOperator D E X) ∧
    (a*(1-b)/(b*(1-a))) • loss b (schurOperator D E X) ≤
      loss a (schurOperator D E X) := by
  obtain ⟨h0, h1⟩ := schurOperator_pos_contraction hD hE X hblock
  exact ⟨h0, h1, loss_nonneg h0 h1 ha.le (lt_of_le_of_lt hab hb),
    loss_comparison h0 h1 ha hab hb⟩

omit [Fintype n] in
/-- The positive resolvent denominator is derived from the full spectral bound. -/
theorem resolvent_denominator_posDef [Finite n] {T : Matrix n n ℂ} (h0 : 0 ≤ T) (h1 : T ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : (1-a • T).PosDef := by
  let _ := Fintype.ofFinite n
  have hT := h0.posSemidef.isHermitian.isSelfAdjoint
  have hc : cfc (fun x : ℝ => 1-a*x) T = 1-a • T := by
    rw [cfc_sub _ _ T (T.finite_real_spectrum.continuousOn _)
      (T.finite_real_spectrum.continuousOn _), cfc_const_one ℝ T hT,
      cfc_const_mul_id a T hT]
  rw [← hc]
  exact ((cfc_isStrictlyPositive_iff _ T (T.finite_real_spectrum.continuousOn _)
    hT).mpr (fun x hx => denominator_pos ha ha1
      (spectrum_mem_unit_interval h0 h1 hx).2)).posDef

/-- Exact loss as input identity minus the scaled output resolvent. -/
theorem loss_eq_deficit {T : Matrix n n ℂ} (h0 : 0 ≤ T) (h1 : T ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    loss a T = 1 - (1-a) • (1-a • T)⁻¹ := by
  have hT := h0.posSemidef.isHermitian.isSelfAdjoint
  rw [loss_eq_cfc h0 h1 ha ha1, resolvent_eq_cfc h0 h1 ha ha1,
    ← cfc_const_mul _ _ T (T.finite_real_spectrum.continuousOn _),
    ← cfc_const_one ℝ T hT,
    ← cfc_sub _ _ T (T.finite_real_spectrum.continuousOn _)
      (T.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  unfold lossScalar
  have hd := denominator_pos ha ha1 (spectrum_mem_unit_interval h0 h1 hx).2
  field_simp [hd.ne']
  ring

lemma whitener_isHermitian {D : Matrix n n ℂ} : (whitener D).IsHermitian :=
  ((CFC.sqrt_nonneg D).posSemidef.inv).isHermitian

lemma whitener_isUnit {D : Matrix n n ℂ} (hD : D.PosDef) : IsUnit (whitener D) := by
  have hsq : CFC.sqrt D * CFC.sqrt D = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt D) := (IsUnit.mul_iff.mp (hsq.symm ▸ hD.isUnit)).1
  exact Matrix.isUnit_nonsing_inv_iff.mpr hu

lemma whitener_square {D : Matrix n n ℂ} (hD : D.PosDef) :
    whitener D * (whitener D)ᴴ = D⁻¹ := by
  rw [whitener_isHermitian]
  have hsq : CFC.sqrt D * CFC.sqrt D = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  exact (Matrix.mul_inv_rev (CFC.sqrt D) (CFC.sqrt D)).symm.trans
    (congrArg (fun A : Matrix n n ℂ => A⁻¹) hsq)

/-- Schur complement of `E` with the cross product weighted by `a`. -/
def schurComplement (a : ℝ) (D : Matrix n n ℂ) (E : Matrix m m ℂ)
    (X : Matrix n m ℂ) : Matrix n n ℂ := D-a • (X * E⁻¹ * Xᴴ)

lemma whiten_schurComplement {D : Matrix n n ℂ} {E : Matrix m m ℂ}
    (hD : D.PosDef) (X : Matrix n m ℂ) (a : ℝ) :
    whitener D * schurComplement a D E X * (whitener D)ᴴ =
      1-a • schurOperator D E X := by
  simp only [schurComplement, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    whitener_normalizes hD, schurOperator]

theorem schurComplement_isUnit {D : Matrix n n ℂ} {E : Matrix m m ℂ}
    (hD : D.PosDef) (hE : E.PosDef) (X : Matrix n m ℂ)
    (hblock : (fromBlocks D X Xᴴ E).PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : IsUnit (schurComplement a D E X) := by
  obtain ⟨h0, h1⟩ := schurOperator_pos_contraction hD hE X hblock
  have hw : IsUnit (whitener D * schurComplement a D E X * (whitener D)ᴴ) := by
    rw [whiten_schurComplement hD]
    exact (resolvent_denominator_posDef h0 h1 ha ha1).isUnit
  exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hw).1).2

/-- The normalized resolvent is the actual inverse Schur complement. -/
theorem schurComplement_inverse {D : Matrix n n ℂ} {E : Matrix m m ℂ}
    (hD : D.PosDef) (X : Matrix n m ℂ) (a : ℝ) :
    (schurComplement a D E X)⁻¹ =
      whitener D * (1-a • schurOperator D E X)⁻¹ * (whitener D)ᴴ := by
  have hW := whitener_isHermitian (D := D)
  have hWd := (Matrix.isUnit_iff_isUnit_det _).mp (whitener_isUnit hD)
  rw [← whiten_schurComplement hD X a, hW]
  simp only [Matrix.mul_inv_rev, ← mul_assoc, Matrix.mul_nonsing_inv _ hWd,
    one_mul]
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ hWd]

/-- A generic actual block inverse exposes its diagonal Schur resolvent. -/
lemma block_inverse_diagonal {D : Matrix n n ℂ} {E : Matrix m m ℂ}
    (hE : IsUnit E) (Y : Matrix n m ℂ)
    (hS : IsUnit (D - Y * E⁻¹ * Yᴴ)) :
    ((fromBlocks D Y Yᴴ E)⁻¹).toBlocks₁₁ = (D-Y * E⁻¹ * Yᴴ)⁻¹ := by
  let := hE.invertible
  have hs : IsUnit (D-Y * ⅟E * Yᴴ) := by simpa only [invOf_eq_nonsing_inv] using hS
  let := hs.invertible
  let := Matrix.fromBlocks₂₂Invertible D Y Yᴴ E
  have hi := Matrix.invOf_fromBlocks₂₂_eq D Y Yᴴ E
  simpa only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₁₁] using
    congrArg Matrix.toBlocks₁₁ hi

/-- The actual block pencil `B-vC` in its diagonal/off-diagonal decomposition. -/
def overlapBlock (v : ℝ) (D : Matrix n n ℂ) (E : Matrix m m ℂ)
    (X : Matrix n m ℂ) : Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  fromBlocks D (-(v • X)) (-(v • Xᴴ)) E

theorem overlapBlock_inverse_diagonal {D : Matrix n n ℂ} {E : Matrix m m ℂ}
    (hD : D.PosDef) (hE : E.PosDef) (X : Matrix n m ℂ)
    (hblock : (fromBlocks D X Xᴴ E).PosSemidef)
    {v : ℝ} (hv : v ^ 2 < 1) :
    ((overlapBlock v D E X)⁻¹).toBlocks₁₁ =
      whitener D * (1-v^2 • schurOperator D E X)⁻¹ * (whitener D)ᴴ := by
  have hY : (-(v • X))ᴴ = -(v • Xᴴ) := by simp
  have hS : D - (-(v • X)) * E⁻¹ * (-(v • X))ᴴ = schurComplement (v^2) D E X := by
    rw [hY]
    simp only [Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      schurComplement, pow_two]
  rw [overlapBlock, ← hY,
    block_inverse_diagonal hE.isUnit _ (hS.symm ▸ schurComplement_isUnit hD hE X hblock
      (sq_nonneg v) hv), hS, schurComplement_inverse hD X (v^2)]

/-- Exact source loss identity after returning to the original diagonal block. -/
theorem overlapBlock_deficit {D : Matrix n n ℂ} {E : Matrix m m ℂ}
    (hD : D.PosDef) (hE : E.PosDef) (X : Matrix n m ℂ)
    (hblock : (fromBlocks D X Xᴴ E).PosSemidef)
    {v : ℝ} (hv : v ^ 2 < 1) :
    D⁻¹ - (1-v^2) • ((overlapBlock v D E X)⁻¹).toBlocks₁₁ =
      whitener D * loss (v^2) (schurOperator D E X) * (whitener D)ᴴ := by
  obtain ⟨h0, h1⟩ := schurOperator_pos_contraction hD hE X hblock
  rw [overlapBlock_inverse_diagonal hD hE X hblock hv,
    loss_eq_deficit h0 h1 (sq_nonneg v) hv]
  simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc,
    whitener_square hD]

/-- The complete finite block-resolvent loss comparison in the original
coordinates, with the source's literal overlap factor. -/
theorem overlapBlock_loss_comparison {D : Matrix n n ℂ} {E : Matrix m m ℂ}
    (hD : D.PosDef) (hE : E.PosDef) (X : Matrix n m ℂ)
    (hblock : (fromBlocks D X Xᴴ E).PosSemidef)
    {c v : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1) :
    (c^2*(1-v^2)/(v^2*(1-c^2))) •
      (D⁻¹-(1-v^2) • ((overlapBlock v D E X)⁻¹).toBlocks₁₁) ≤
      D⁻¹-(1-c^2) • ((overlapBlock c D E X)⁻¹).toBlocks₁₁ := by
  have hv0 : 0 < v := lt_of_lt_of_le hc hcv
  have hc1 : c < 1 := lt_of_le_of_lt hcv hv
  have hc2 : 0 < c^2 := sq_pos_of_pos hc
  have hcv2 : c^2 ≤ v^2 := by nlinarith
  have hv2 : v^2 < 1 := by nlinarith
  have hc2lt : c^2 < 1 := by nlinarith
  obtain ⟨h0, h1⟩ := schurOperator_pos_contraction hD hE X hblock
  have hl := loss_comparison h0 h1 hc2 hcv2 hv2
  rw [overlapBlock_deficit hD hE X hblock hv2,
    overlapBlock_deficit hD hE X hblock hc2lt]
  have hp := (Matrix.le_iff.mp hl).mul_mul_conjTranspose_same (whitener D)
  apply Matrix.le_iff.mpr
  simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] using hp


end C149.OverlapLoss
