/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DualGram
public import LeanPool.C149.C149.SpectralGap
public import LeanPool.C149.C149.FixedHelperWhitening

/-! # Finite-threshold mass bounds for the physical output state -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.ThresholdMass

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Orthogonal range projection when the rectangular column Gram is invertible. -/
def rangeProjection (W : Matrix n m ℂ) : Matrix n n ℂ :=
  W * (Wᴴ * W)⁻¹ * Wᴴ

omit [DecidableEq n] in
theorem rangeProjection_hermitian (W : Matrix n m ℂ) :
    (rangeProjection W).IsHermitian := by
  change (rangeProjection W)ᴴ = rangeProjection W
  simp [rangeProjection, conjTranspose_mul, (isHermitian_conjTranspose_mul_self W).inv.eq,
    Matrix.mul_assoc]

omit [DecidableEq n] in
theorem rangeProjection_idempotent (W : Matrix n m ℂ)
    (hG : IsUnit (Wᴴ * W)) :
    rangeProjection W * rangeProjection W = rangeProjection W := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hG
  unfold rangeProjection
  calc
    _ = W * (Wᴴ * W)⁻¹ * (Wᴴ * W) * (Wᴴ * W)⁻¹ * Wᴴ := by
      simp only [Matrix.mul_assoc]
    _ = W * (Wᴴ * W)⁻¹ * Wᴴ := by
      rw [Matrix.nonsing_inv_mul_cancel_right _ _ hd]

theorem rangeProjection_contains (W : Matrix n m ℂ)
    (hG : IsUnit (Wᴴ * W)) :
    (1 - rangeProjection W) * W = 0 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hPW : rangeProjection W * W = W := by
    dsimp [rangeProjection]
    calc
      _ = W * (Wᴴ * W)⁻¹ * (Wᴴ * W) := by rw [Matrix.mul_assoc]
      _ = W := Matrix.nonsing_inv_mul_cancel_right (Wᴴ * W) W hd
  simp [Matrix.sub_mul, hPW]

omit [DecidableEq n] in
/-- Cyclic trace turns the physical range projection into the compressed
signal paired with the inverse column Gram. -/
theorem rangeProjection_trace (W : Matrix n m ℂ) (R : Matrix n n ℂ) :
    C003B.BlockGap.rTr (R * rangeProjection W) =
      C003B.BlockGap.rTr ((Wᴴ * R * W) * (Wᴴ * W)⁻¹) := by
  calc
    _ = C003B.BlockGap.rTr ((R * W) * ((Wᴴ * W)⁻¹ * Wᴴ)) := by
      simp only [rangeProjection, Matrix.mul_assoc]
    _ = C003B.BlockGap.rTr (((Wᴴ * W)⁻¹ * Wᴴ) * (R * W)) :=
      C003B.BlockGap.rTr_mul_comm _ _
    _ = C003B.BlockGap.rTr ((Wᴴ * W)⁻¹ * (Wᴴ * R * W)) := by
      congr 1
      simp only [Matrix.mul_assoc]
    _ = C003B.BlockGap.rTr ((Wᴴ * R * W) * (Wᴴ * W)⁻¹) :=
      C003B.BlockGap.rTr_mul_comm _ _

variable {k I J : Type*} [Fintype k] [Fintype I] [Fintype J]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]

/-- Actual input low-subspace projection represented by independently
indexed isometric column families. -/
def inputProjection (U : Matrix k I ℂ) (V : Matrix k J ℂ) :
    Matrix (k ⊕ k) (k ⊕ k) ℂ :=
  C149.DualGram.helperColumns U V * (C149.DualGram.helperColumns U V)ᴴ

omit [DecidableEq k] [DecidableEq I] [DecidableEq J] in
theorem input_mass_compression (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (C₀ C₁ : Matrix k k ℂ) :
    C003B.BlockGap.rTr
      (C149.PhysicalHS.reference C₀ C₁ * inputProjection U V) =
      C003B.BlockGap.rTr (fromBlocks (Uᴴ * C₀ * U) 0 0 (Vᴴ * C₁ * V)) := by
  calc
    _ = C003B.BlockGap.rTr
        ((C149.PhysicalHS.reference C₀ C₁ * C149.DualGram.helperColumns U V) *
          (C149.DualGram.helperColumns U V)ᴴ) := by
          simp only [inputProjection, Matrix.mul_assoc]
    _ = C003B.BlockGap.rTr
        ((C149.DualGram.helperColumns U V)ᴴ *
          (C149.PhysicalHS.reference C₀ C₁ * C149.DualGram.helperColumns U V)) :=
          C003B.BlockGap.rTr_mul_comm _ _
    _ = _ := by
      simp [C149.DualGram.helperColumns, C149.PhysicalHS.reference,
        fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_assoc]

/-- The overlap order bound already makes the rectangular dual Gram core
invertible, including when either low-index type is empty. -/
theorem core_isUnit_of_overlap_order (c q : ℝ) (Q : Matrix I J ℂ)
    (hd : 0 < 1 - c ^ 2 * q ^ 2)
    (hq₀ : Q * Qᴴ ≤ q ^ 2 • (1 : Matrix I I ℂ)) :
    IsUnit (C149.DualGram.core c Q) := by
  have hlo : (1 - c ^ 2 * q ^ 2) • (1 : Matrix I I ℂ) ≤ 1 - c^2 • (Q*Qᴴ) := by
    apply Matrix.le_iff.mpr
    have h := (Matrix.le_iff.mp hq₀).smul (sq_nonneg c)
    convert h using 1; module
  have hS := (C149.DualGram.schur_lower_inverse_bound
    ((1 : Matrix I I ℂ)-c^2 • (Q*Qᴴ)) (1 - c ^ 2 * q ^ 2) hd hlo).1
  have hY : (-(c • Q))ᴴ = -(c • Qᴴ) := by simp
  have hcalc : (1 : Matrix I I ℂ) - (-(c • Q)) * (1 : Matrix J J ℂ)⁻¹ *
      (-(c • Q))ᴴ = 1 - c^2 • (Q*Qᴴ) := by
    simp [hY, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  have hS' : IsUnit ((1 : Matrix I I ℂ) - (-(c • Q)) *
      (1 : Matrix J J ℂ)⁻¹ * (-(c • Q))ᴴ) := hcalc.symm ▸ hS
  let : Invertible (1 : Matrix J J ℂ) := invertibleOne
  have hSInv : IsUnit ((1 : Matrix I I ℂ) - (-(c • Q)) *
      ⅟(1 : Matrix J J ℂ) * (-(c • Q))ᴴ) := by
    simpa only [invOf_eq_nonsing_inv] using hS'
  let := hSInv.invertible
  let := Matrix.fromBlocks₂₂Invertible (1 : Matrix I I ℂ)
    (-(c • Q)) (-(c • Q))ᴴ (1 : Matrix J J ℂ)
  simpa only [C149.DualGram.core, hY] using
    (isUnit_of_invertible (fromBlocks (1 : Matrix I I ℂ)
      (-(c • Q)) (-(c • Q))ᴴ (1 : Matrix J J ℂ)))

/-- The actual physical dual columns have an invertible Gram under the same
overlap order hypothesis used for the mass coefficient. -/
theorem physical_dual_gram_isUnit
    (c q : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hd : 0 < 1 - c ^ 2 * q ^ 2)
    (hq₀ : (Uᴴ * V) * (Uᴴ * V)ᴴ ≤ q ^ 2 • (1 : Matrix I I ℂ)) :
    IsUnit ((C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U V)ᴴ *
      C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U V) := by
  have ha : 0 < 1-c^2 := by nlinarith
  have hcUnit : IsUnit (C149.DualGram.core c (Uᴴ*V)) :=
    core_isUnit_of_overlap_order c q (Uᴴ*V) hd hq₀
  rw [C149.DualGram.cq_dualColumns_gram c hc hc1 U V hU hV]
  have hs : IsUnit ((1-c^2)⁻¹ • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ)) :=
    (Matrix.PosDef.one.smul (inv_pos.mpr ha)).isUnit
  have he : (1-c^2)⁻¹ • C149.DualGram.core c (Uᴴ*V) =
      ((1-c^2)⁻¹ • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ)) *
        C149.DualGram.core c (Uᴴ*V) := by simp
  rw [he]
  exact hs.mul hcUnit

/-- DRE24 (3.2) for the literal physical pure-output pair and two arbitrary
isometric low-subspace column families. The rectangular overlap-square order
premises are explicit. The range formula is an orthogonal projector once the
dual column Gram is shown invertible. -/
theorem physical_low_mass_bound
    (c q : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (C₀ C₁ : Matrix k k ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hd : 0 < 1 - c ^ 2 * q ^ 2)
    (hq₀ : (Uᴴ * V) * (Uᴴ * V)ᴴ ≤ q ^ 2 • (1 : Matrix I I ℂ))
    (hq₁ : (Uᴴ * V)ᴴ * (Uᴴ * V) ≤ q ^ 2 • (1 : Matrix J J ℂ)) :
    C003B.BlockGap.rTr
      ((C149.PhysicalHS.cqVectors c * C149.PhysicalHS.reference C₀ C₁ *
          (C149.PhysicalHS.cqVectors c)ᴴ) *
        rangeProjection (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U V)) ≤
      ((1-c^2)/(1 - c ^ 2 * q ^ 2)) *
        C003B.BlockGap.rTr
          (C149.PhysicalHS.reference C₀ C₁ * inputProjection U V) := by
  let Z : Matrix (k ⊕ k) (k ⊕ k) ℂ := C149.PhysicalHS.cqVectors c
  let W : Matrix (k ⊕ k) (I ⊕ J) ℂ := C149.DualGram.dualColumns Z U V
  let Q : Matrix I J ℂ := Uᴴ * V
  have ha : 0 < 1-c^2 := by nlinarith
  have hCore : IsUnit (C149.DualGram.core c Q) :=
    core_isUnit_of_overlap_order c q Q hd hq₀
  have hGram : Wᴴ * W = (1-c^2)⁻¹ • C149.DualGram.core c Q :=
    C149.DualGram.cq_dualColumns_gram c hc hc1 U V hU hV
  have hGramInv : (Wᴴ * W)⁻¹ = (1-c^2) • (C149.DualGram.core c Q)⁻¹ := by
    have hCoreQ : IsUnit (C149.DualGram.core c Q) := hCore
    rw [hGram, C149.PhysicalHS.inv_real_smul hCoreQ (inv_ne_zero ha.ne')]
    simp
  have hcomp : Wᴴ * (Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ) * W =
      fromBlocks (Uᴴ*C₀*U) 0 0 (Vᴴ*C₁*V) :=
    C149.DualGram.dualColumns_compression Z
      (C149.PhysicalHS.cqVectors_isUnit hc hc1) U V C₀ C₁
  have hC₀' : (Uᴴ*C₀*U).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using
      hC₀.mul_mul_conjTranspose_same Uᴴ
  have hC₁' : (Vᴴ*C₁*V).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using
      hC₁.mul_mul_conjTranspose_same Vᴴ
  have hcoreTrace := C149.DualGram.core_signal_trace_le_of_overlap_order
    c q Q (Uᴴ*C₀*U) (Vᴴ*C₁*V) hC₀' hC₁' hd hq₀ hq₁
  calc
    _ = (1-c^2) * C003B.BlockGap.rTr
        (fromBlocks (Uᴴ*C₀*U) 0 0 (Vᴴ*C₁*V) * (C149.DualGram.core c Q)⁻¹) := by
      rw [rangeProjection_trace, hcomp, hGramInv]
      simp only [Matrix.mul_smul, C003B.BlockGap.rTr_smul]
    _ ≤ (1-c^2) * ((1 - c ^ 2 * q ^ 2)⁻¹ *
        C003B.BlockGap.rTr (fromBlocks (Uᴴ*C₀*U) 0 0 (Vᴴ*C₁*V))) :=
      mul_le_mul_of_nonneg_left hcoreTrace ha.le
    _ = ((1-c^2)/(1 - c ^ 2 * q ^ 2)) *
        C003B.BlockGap.rTr (C149.PhysicalHS.reference C₀ C₁ * inputProjection U V) := by
      rw [input_mass_compression]
      ring

/-- DRE24 finite-threshold equation (4.3) for the actual physical output
state and actual input/output spectral cutoffs. The low-column basis identity,
the inverse-dual norm estimate and the two overlap-square order estimates are
explicit premises to be discharged by the corresponding geometry lemmas. -/
theorem physical_finite_threshold_bound [Nonempty k]
    (c q eps t α : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (heps : 0 < eps) (ht : 0 ≤ t) (hα : 0 < α)
    (A B C₀ C₁ : Matrix k k ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hTrC : C003B.PositiveTrace.rTr (C149.PhysicalHS.reference C₀ C₁) = 1)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hPin : inputProjection U V =
      C149.SpectralGap.lowSpectralProjection
        (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian eps)
    (hd : 0 < 1 - c ^ 2 * q ^ 2)
    (hq₀ : (Uᴴ * V) * (Uᴴ * V)ᴴ ≤ q ^ 2 • (1 : Matrix I I ℂ))
    (hq₁ : (Uᴴ * V)ᴴ * (Uᴴ * V) ≤ q ^ 2 • (1 : Matrix J J ℂ))
    (hDnorm : ‖((C149.PhysicalHS.cqVectors (k := k) c)ᴴ)⁻¹‖ ^ 2 ≤ (1 - c)⁻¹) :
    let Z := C149.PhysicalHS.cqVectors (k := k) c
    let R := Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ
    let Pout := C149.SpectralGap.lowSpectralProjection
      ((C149.PhysicalHS.reference_posSemidef hA hB).mul_mul_conjTranspose_same Z).isHermitian t
    C003B.PositiveTrace.rTr (R * Pout) ≤
      (1+α) * ((1-c^2)/(1 - c ^ 2 * q ^ 2)) *
        C003B.PositiveTrace.rTr
          (C149.PhysicalHS.reference C₀ C₁ * inputProjection U V) +
      (1+α⁻¹) * (t/((1 - c)*eps)) := by
  intro Z R Pout
  let S : Matrix (k ⊕ k) (k ⊕ k) ℂ := C149.PhysicalHS.reference A B
  let D : Matrix (k ⊕ k) (k ⊕ k) ℂ := (Zᴴ)⁻¹
  let W : Matrix (k ⊕ k) (I ⊕ J) ℂ := C149.DualGram.dualColumns Z U V
  let Pw : Matrix (k ⊕ k) (k ⊕ k) ℂ := rangeProjection W
  have hG : IsUnit (Wᴴ*W) :=
    physical_dual_gram_isUnit c q hc hc1 U V hU hV hd hq₀
  have hPw : Pw.IsHermitian := rangeProjection_hermitian W
  have hPw2 : Pw*Pw=Pw := rangeProjection_idempotent W hG
  have hDinv : D*Zᴴ=1 := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose Z).mpr
        (C149.PhysicalHS.cqVectors_isUnit hc hc1))
    exact Matrix.nonsing_inv_mul _ hu
  have hWrange : (1-Pw)*D*
      C149.SpectralGap.lowSpectralProjection
        (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian eps = 0 := by
    rw [← hPin]
    have hcontains := rangeProjection_contains W hG
    calc
      _ = ((1-Pw)*W) * (C149.DualGram.helperColumns U V)ᴴ := by
        simp only [inputProjection, W, C149.DualGram.dualColumns,
          D, Matrix.mul_assoc]
      _ = 0 := by rw [hcontains]; simp
  have hS : S.PosSemidef := C149.PhysicalHS.reference_posSemidef hA hB
  have hgap := C149.SpectralGap.actual_spectral_gap_c
    hS hPw hPw2 heps hc hc1 ht hDinv hWrange hDnorm
  have hPout : Pout.IsHermitian := by
    exact C003B.BlockGap.spectralProjection_hermitian
      (hS.mul_mul_conjTranspose_same Z).isHermitian
      (Finset.univ.filter fun i => (hS.mul_mul_conjTranspose_same Z).isHermitian.eigenvalues i ≤ t)
  have hPout2 : Pout*Pout=Pout := by
    exact C003B.BlockGap.spectralProjection_idempotent
      (hS.mul_mul_conjTranspose_same Z).isHermitian
      (Finset.univ.filter fun i => (hS.mul_mul_conjTranspose_same Z).isHermitian.eigenvalues i ≤ t)
  have hR : R.PosSemidef :=
    (C149.PhysicalHS.reference_posSemidef hC₀ hC₁).mul_mul_conjTranspose_same Z
  have hRtr : C003B.PositiveTrace.rTr R = 1 := by
    change (Matrix.trace R).re = 1
    rw [C149.PhysicalHS.cq_pinched_trace C₀ C₁ hc hc1]
    exact hTrC
  have hζ : 0 ≤ t/((1 - c)*eps) :=
    div_nonneg ht (mul_nonneg (sub_nonneg.mpr hc1.le) heps.le)
  have hOrder := C149.ProjectionOrder.projection_trace_of_gap
    hPout hPout2 hPw hPw2 hR hRtr hζ hα hgap
  have hMass := physical_low_mass_bound c q hc hc1 U V hU hV C₀ C₁
    hC₀ hC₁ hd hq₀ hq₁
  have hMass' : C003B.PositiveTrace.rTr (R*Pw) ≤
      ((1-c^2)/(1 - c ^ 2 * q ^ 2)) * C003B.PositiveTrace.rTr
        (C149.PhysicalHS.reference C₀ C₁ * inputProjection U V) := hMass
  calc
    _ ≤ (1+α)*C003B.PositiveTrace.rTr (R*Pw) +
      (1+α⁻¹)*(t/((1 - c)*eps)) := hOrder
    _ ≤ (1+α)*(((1-c^2)/(1 - c ^ 2 * q ^ 2)) *
        C003B.PositiveTrace.rTr (C149.PhysicalHS.reference C₀ C₁ * inputProjection U V)) +
      (1+α⁻¹)*(t/((1 - c)*eps)) := by
        gcongr
    _ = _ := by ring


end C149.ThresholdMass
