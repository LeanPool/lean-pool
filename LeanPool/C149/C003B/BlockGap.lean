/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic

/-!
# Matrix block-gap and Schur-compression estimates

Hilbert–Schmidt cross-block bounds and Schur-compression identities for finite
complex matrices.
-/

@[expose] public section

namespace C003B.BlockGap
open Matrix
open scoped ComplexOrder MatrixOrder

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Real trace of an actual complex matrix. -/
def rTr (A : Matrix m m ℂ) : ℝ := (Matrix.trace A).re

/-- Squared Hilbert--Schmidt norm; no ambient matrix norm is used. -/
def HSsq (A : Matrix m n ℂ) : ℝ := rTr (A * Aᴴ)

@[simp] theorem rTr_add (A B : Matrix m m ℂ) : rTr (A + B) = rTr A + rTr B := by
  simp [rTr, trace_add]
@[simp] theorem rTr_sub (A B : Matrix m m ℂ) : rTr (A - B) = rTr A - rTr B := by
  simp [rTr, trace_sub]
@[simp] theorem rTr_one [DecidableEq m] : rTr (1 : Matrix m m ℂ) = Fintype.card m := by
  simp [rTr]
@[simp] theorem rTr_smul (a : ℝ) (A : Matrix m m ℂ) : rTr (a • A) = a * rTr A := by
  simp [rTr, trace_smul, Complex.real_smul]

theorem rTr_mul_comm (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    rTr (A * B) = rTr (B * A) := by rw [rTr, trace_mul_comm]; rfl

theorem rTr_nonneg {A : Matrix m m ℂ} (hA : A.PosSemidef) : 0 ≤ rTr A :=
  Complex.re_le_re hA.trace_nonneg

theorem rTr_mul_nonneg {A B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ rTr (A * B) := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hX, star_eq_conjTranspose, Matrix.mul_assoc, rTr_mul_comm]
  exact rTr_nonneg (hB.mul_mul_conjTranspose_same X)

/-- Either Gram orientation gives the same Hilbert--Schmidt square. -/
theorem HSsq_eq_adjoint_trace (A : Matrix m n ℂ) : HSsq A = rTr (Aᴴ * A) := by
  exact rTr_mul_comm A Aᴴ

theorem HSsq_eq_sum (A : Matrix m n ℂ) :
    HSsq A = ∑ i, ∑ j, ‖A i j‖^2 := by
  simp [HSsq, rTr, trace, Matrix.mul_apply, conjTranspose_apply,
    ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

theorem HSsq_nonneg (A : Matrix m n ℂ) : 0 ≤ HSsq A := by
  rw [HSsq_eq_sum]; positivity

@[simp] theorem rTr_fromBlocks (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    rTr (fromBlocks A B C D) = rTr A + rTr D := by
  simp [rTr, trace, Fintype.sum_sum_type, fromBlocks]

theorem rTr_eq_blocks (R : Matrix (m ⊕ n) (m ⊕ n) ℂ) :
    rTr R = rTr R.toBlocks₁₁ + rTr R.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks R, rTr_fromBlocks]

/-- The rank hypothesis is expressed as its actual trace-r consequence. -/
theorem projection_leakage [DecidableEq m]
    (R : Matrix (m ⊕ n) (m ⊕ n) ℂ) (htrace : rTr R = Fintype.card m) :
    rTr R.toBlocks₂₂ = rTr (1 - R.toBlocks₁₁) := by
  have h := rTr_eq_blocks R
  simp only [rTr_sub, rTr_one]
  linarith

theorem block00_mul (R S : Matrix (m ⊕ n) (m ⊕ n) ℂ) :
    (R * S).toBlocks₁₁ = R.toBlocks₁₁ * S.toBlocks₁₁ + R.toBlocks₁₂ * S.toBlocks₂₁ := by
  conv_lhs =>
    rw [← fromBlocks_toBlocks R, ← fromBlocks_toBlocks S, fromBlocks_multiply,
      toBlocks_fromBlocks₁₁]

omit [Fintype m] [Fintype n] in
theorem block01_star {R : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hR : R.IsHermitian) :
    R.toBlocks₂₁ = R.toBlocks₁₂ᴴ := by
  ext i j
  exact (hR.apply (Sum.inr i) (Sum.inl j)).symm

omit [Fintype m] [Fintype n] in
theorem block00_hermitian {R : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hR : R.IsHermitian) :
    R.toBlocks₁₁.IsHermitian := hR.submatrix Sum.inl

/-- Projection idempotence gives the exact cross-block HS identity. -/
theorem projection_HSsq_identity {R : Matrix (m ⊕ n) (m ⊕ n) ℂ}
    (hR : R.IsHermitian) (hid : R * R = R) :
    HSsq R.toBlocks₁₂ = rTr (R.toBlocks₁₁ - R.toBlocks₁₁ * R.toBlocks₁₁) := by
  have h := block00_mul R R
  rw [hid, block01_star hR] at h
  unfold HSsq
  congr 1
  exact eq_sub_of_add_eq (by rw [add_comm]; exact h.symm)

/-- The cross-block HS mass is at most diagonal leakage, directly from idempotence. -/
theorem projection_HSsq_le [DecidableEq m]
    {R : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hR : R.IsHermitian) (hid : R * R = R) :
    HSsq R.toBlocks₁₂ ≤ rTr (1 - R.toBlocks₁₁) := by
  rw [projection_HSsq_identity hR hid]
  have hQ : (1-R.toBlocks₁₁).IsHermitian := isHermitian_one.sub (block00_hermitian hR)
  have hn := rTr_nonneg (posSemidef_conjTranspose_mul_self (1-R.toBlocks₁₁))
  rw [hQ.eq] at hn
  have heq : (1-R.toBlocks₁₁)*(1-R.toBlocks₁₁) =
      (1-R.toBlocks₁₁)-(R.toBlocks₁₁-R.toBlocks₁₁*R.toBlocks₁₁) := by noncomm_ring
  rw [heq, rTr_sub] at hn
  linarith

/-- Actual finite complex Hilbert--Schmidt Cauchy--Schwarz, written as a trace. -/
theorem cross_trace_le (A B : Matrix m n ℂ) :
    rTr (A * Bᴴ) ≤ Real.sqrt (HSsq A) * Real.sqrt (HSsq B) := by
  have heq : rTr (A*Bᴴ) = ∑ z : m × n, (A z.1 z.2 * star (B z.1 z.2)).re := by
    simp [rTr, trace, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  rw [heq]
  calc
    _ ≤ ∑ z : m × n, ‖A z.1 z.2‖*‖B z.1 z.2‖ := by
      apply Finset.sum_le_sum
      intro z hz
      simpa only [norm_mul, norm_star] using
        Complex.re_le_norm (A z.1 z.2 * star (B z.1 z.2))
    _ ≤ Real.sqrt (∑ z : m × n, ‖A z.1 z.2‖^2) *
        Real.sqrt (∑ z : m × n, ‖B z.1 z.2‖^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by simp [HSsq_eq_sum, Fintype.sum_prod_type]

theorem projection_posSemidef {R : Matrix m m ℂ} (hR : R.IsHermitian)
    (hid : R * R = R) : R.PosSemidef := by
  simpa only [hR.eq, hid] using posSemidef_conjTranspose_mul_self R

theorem complement_projection_posSemidef [DecidableEq m]
    {R : Matrix m m ℂ} (hR : R.IsHermitian) (hid : R * R = R) :
    (1 - R).PosSemidef := by
  apply projection_posSemidef (isHermitian_one.sub hR)
  calc
    (1-R)*(1-R)=1-R-R+R*R := by noncomm_ring
    _=1-R := by rw [hid]; abel

/-- Nonnegative leakage and its HS comparison for a genuine trace-r projection. -/
theorem projection_leakage_nonneg
    {R : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hR : R.IsHermitian) (hid : R * R = R) :
    0 ≤ rTr R.toBlocks₂₂ :=
  rTr_nonneg ((projection_posSemidef hR hid).submatrix Sum.inr)

@[simp] theorem rTr_conjTranspose (A : Matrix m m ℂ) : rTr Aᴴ = rTr A := by
  simp [rTr, trace_conjTranspose]

theorem rTr_adjoint_pair (A B : Matrix m n ℂ) :
    rTr (Aᴴ * B) = rTr (A * Bᴴ) := by
  rw [← rTr_conjTranspose (Aᴴ*B), conjTranspose_mul, conjTranspose_conjTranspose,
    rTr_mul_comm]

theorem block_trace_expansion (R : Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (H0 : Matrix m m ℂ) (C : Matrix m n ℂ) (H1 : Matrix n n ℂ) :
    rTr (R * fromBlocks H0 C Cᴴ H1) =
      rTr (R.toBlocks₁₁ * H0) + rTr (R.toBlocks₁₂ * Cᴴ) +
      rTr (R.toBlocks₂₁ * C) + rTr (R.toBlocks₂₂ * H1) := by
  conv_lhs => rw [← fromBlocks_toBlocks R, fromBlocks_multiply, rTr_fromBlocks, rTr_add, rTr_add]
  ring

/-- Generic rank-r block-gap estimate for actual complex matrices and Loewner gaps. -/
theorem projection_block_gap [DecidableEq m] [DecidableEq n]
    {R : Matrix (m ⊕ n) (m ⊕ n) ℂ}
    (hR : R.IsHermitian) (hid : R * R = R) (htrace : rTr R = Fintype.card m)
    (H0 : Matrix m m ℂ) (C : Matrix m n ℂ) (H1 : Matrix n n ℂ)
    (α β : ℝ) (h0 : (H0 - α • (1 : Matrix m m ℂ)).PosSemidef)
    (h1 : (β • (1 : Matrix n n ℂ) - H1).PosSemidef) :
    rTr (R * fromBlocks H0 C Cᴴ H1) - rTr H0 ≤
      -(α - β) * rTr R.toBlocks₂₂ + 2 * Real.sqrt (HSsq C) * Real.sqrt (rTr R.toBlocks₂₂) := by
  have hRp := projection_posSemidef hR hid
  have hD : R.toBlocks₂₂.PosSemidef := hRp.submatrix Sum.inr
  have hQ : (1-R.toBlocks₁₁).PosSemidef := by
    have he : (1-R).submatrix Sum.inl Sum.inl = 1-R.toBlocks₁₁ := by
      ext i j; simp [Matrix.one_apply, toBlocks₁₁]
    rw [← he]
    exact (complement_projection_posSemidef hR hid).submatrix Sum.inl
  have ht := projection_leakage R htrace
  have hleft := rTr_mul_nonneg hQ h0
  have hright := rTr_mul_nonneg hD h1
  have heq : (1-R.toBlocks₁₁)*H0=H0-R.toBlocks₁₁*H0 := by
    rw [sub_mul, one_mul]
  simp only [mul_sub, Matrix.mul_smul, mul_one, rTr_sub, rTr_smul] at hleft hright
  rw [heq, rTr_sub] at hleft
  have ht' : rTr R.toBlocks₂₂ = rTr (1 : Matrix m m ℂ) - rTr R.toBlocks₁₁ := by
    simpa only [rTr_sub] using ht
  rw [← mul_sub, ← ht'] at hleft
  have hcross := cross_trace_le R.toBlocks₁₂ C
  have hhs : HSsq R.toBlocks₁₂ ≤ rTr R.toBlocks₂₂ := by
    rw [ht]; exact projection_HSsq_le hR hid
  have hcross' : rTr (R.toBlocks₁₂*Cᴴ) ≤
      Real.sqrt (HSsq C)*Real.sqrt (rTr R.toBlocks₂₂) := by
    calc
      _ ≤ Real.sqrt (HSsq R.toBlocks₁₂)*Real.sqrt (HSsq C) := hcross
      _ ≤ Real.sqrt (rTr R.toBlocks₂₂)*Real.sqrt (HSsq C) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhs) (Real.sqrt_nonneg _)
      _ = _ := by ring
  rw [block_trace_expansion, block01_star hR, rTr_adjoint_pair]
  linarith

/-- Complete the square, with all square-root and division signs explicit. -/
theorem gap_complete_square (g c t : ℝ) (hg : 0 < g) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    -g * t + 2 * Real.sqrt c * Real.sqrt t ≤ c / g := by
  apply (le_div_iff₀ hg).mpr
  have h := sq_nonneg (g*Real.sqrt t-Real.sqrt c)
  rw [sub_sq, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hc] at h
  nlinarith

/-- Uniform block-gap correction, now derived from actual matrices rather than assumed. -/
theorem projection_block_gap_uniform [DecidableEq m] [DecidableEq n]
    {R : Matrix (m ⊕ n) (m ⊕ n) ℂ}
    (hR : R.IsHermitian) (hid : R * R = R) (htrace : rTr R = Fintype.card m)
    (H0 : Matrix m m ℂ) (C : Matrix m n ℂ) (H1 : Matrix n n ℂ)
    (α β : ℝ) (hgap : β < α) (h0 : (H0 - α • (1 : Matrix m m ℂ)).PosSemidef)
    (h1 : (β • (1 : Matrix n n ℂ) - H1).PosSemidef) :
    rTr (R * fromBlocks H0 C Cᴴ H1) ≤ rTr H0 + HSsq C / (α - β) := by
  have hb := projection_block_gap hR hid htrace H0 C H1 α β h0 h1
  have hs := gap_complete_square (α-β) (HSsq C) (rTr R.toBlocks₂₂)
    (sub_pos.mpr hgap) (HSsq_nonneg C) (projection_leakage_nonneg hR hid)
  linarith

/-- The actual finite-dimensional Schur short to the first coordinate block. -/
noncomputable def schurShort [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (D : Matrix n n ℂ) : Matrix m m ℂ := A-B*D⁻¹*Bᴴ

/-- Embed a matrix as a supported first-coordinate block. -/
def supportedBlock (X : Matrix m m ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks X 0 0 0

omit [Fintype m] [Fintype n] in
theorem subtract_supportedBlock (A X : Matrix m m ℂ) (B : Matrix m n ℂ)
    (D : Matrix n n ℂ) :
    fromBlocks A B Bᴴ D - supportedBlock (n := n) X = fromBlocks (A-X) B Bᴴ D := by
  ext i j; cases i <;> cases j <;> simp [fromBlocks, supportedBlock]

omit [Fintype m] in
/-- Schur shorting is the greatest supported Loewner minorant for a definite lower block. -/
theorem schurShort_order_iff [DecidableEq n] (A X : Matrix m m ℂ)
    (B : Matrix m n ℂ) (D : Matrix n n ℂ) (hD : D.PosDef) :
    (fromBlocks A B Bᴴ D - supportedBlock (n := n) X).PosSemidef ↔
      (schurShort A B D-X).PosSemidef := by
  let := hD.isUnit.invertible
  rw [subtract_supportedBlock, PosDef.fromBlocks₂₂ (A-X) B hD]
  have he : A-X-B*D⁻¹*Bᴴ = schurShort A B D-X := by unfold schurShort; abel
  rw [he]

omit [Fintype m] in
/-- Genuine Loewner domination by the Schur short, requiring no spectral assertion. -/
theorem schurShort_minorant [DecidableEq n] (A : Matrix m m ℂ)
    (B : Matrix m n ℂ) (D : Matrix n n ℂ) (hD : D.PosDef) :
    (fromBlocks A B Bᴴ D - supportedBlock (n := n) (schurShort A B D)).PosSemidef := by
  rw [schurShort_order_iff A (schurShort A B D) B D hD, sub_self]
  exact PosSemidef.zero

omit [Fintype m] in
theorem schurShort_posSemidef [DecidableEq n] (A : Matrix m m ℂ)
    (B : Matrix m n ℂ) (D : Matrix n n ℂ) (hD : D.PosDef)
    (hH : (fromBlocks A B Bᴴ D).PosSemidef) : (schurShort A B D).PosSemidef := by
  let := hD.isUnit.invertible
  exact (PosDef.fromBlocks₂₂ A B hD).mp hH

/-- Every actual idempotent complex matrix has real trace equal to its matrix rank. -/
theorem idempotent_trace_rank (R : Matrix m m ℂ) (hid : R * R = R) :
    rTr R = (R.rank : ℝ) := by
  classical
  have he : IsIdempotentElem R.toLin' := by
    change R.toLin' ∘ₗ R.toLin' = R.toLin'
    simp only [Matrix.toLin'_apply']
    rw [← Matrix.mulVecLin_mul, hid]
  have h := (LinearMap.IsIdempotentElem.isProj_range R.toLin' he).trace
  rw [Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq] at h
  simpa only [rTr, Matrix.finrank_range_mulVecLin, Complex.natCast_re] using
    congrArg Complex.re h

/-- Rank-r formulation of diagonal projection leakage. -/
theorem rank_projection_leakage [DecidableEq m]
    (R : Matrix (m ⊕ n) (m ⊕ n) ℂ) (hid : R * R = R)
    (hrank : R.rank = Fintype.card m) :
    rTr R.toBlocks₂₂ = rTr (1 - R.toBlocks₁₁) := by
  apply projection_leakage R
  rw [idempotent_trace_rank R hid, hrank]

/-- The generic block-gap theorem with actual matrix rank as hypothesis. -/
theorem rank_projection_block_gap_uniform [DecidableEq m] [DecidableEq n]
    {R : Matrix (m ⊕ n) (m ⊕ n) ℂ}
    (hR : R.IsHermitian) (hid : R * R = R) (hrank : R.rank = Fintype.card m)
    (H0 : Matrix m m ℂ) (C : Matrix m n ℂ) (H1 : Matrix n n ℂ)
    (α β : ℝ) (hgap : β < α) (h0 : (H0 - α • (1 : Matrix m m ℂ)).PosSemidef)
    (h1 : (β • (1 : Matrix n n ℂ) - H1).PosSemidef) :
    rTr (R * fromBlocks H0 C Cᴴ H1) ≤ rTr H0 + HSsq C / (α - β) := by
  apply projection_block_gap_uniform hR hid _ H0 C H1 α β hgap h0 h1
  rw [idempotent_trace_rank R hid, hrank]

/-- The definite Schur short really is the inverse of the inverse compression. -/
theorem schurShort_inverse_compression [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (fromBlocks A B Bᴴ D).PosDef) :
    schurShort A B D = ((fromBlocks A B Bᴴ D)⁻¹).toBlocks₁₁⁻¹ := by
  have hD : D.PosDef := by
    have hc := hH.submatrix Sum.inr_injective
    change (fromBlocks A B Bᴴ D).toBlocks₂₂.PosDef at hc
    simpa only [toBlocks_fromBlocks₂₂] using hc
  let := hD.isUnit.invertible
  let := hH.isUnit.invertible
  let := Matrix.invertibleOfFromBlocks₂₂Invertible A B Bᴴ D
  have hi := Matrix.invOf_fromBlocks₂₂_eq A B Bᴴ D
  simp only [Matrix.invOf_eq_nonsing_inv] at hi
  have hb : ((fromBlocks A B Bᴴ D)⁻¹).toBlocks₁₁=(A-B*D⁻¹*Bᴴ)⁻¹ := by
    rw [hi, toBlocks_fromBlocks₁₁]
  rw [hb]
  have he : Invertible (A-B*D⁻¹*Bᴴ) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using
      (inferInstance : Invertible (A-B*⅟D*Bᴴ))
  let := he
  exact (Matrix.inv_inv_of_invertible (A-B*D⁻¹*Bᴴ)).symm

/-- Exact squared-slack identity behind the generic gap optimization. -/
theorem gap_square_identity (g c t : ℝ) (hg : g ≠ 0) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    -g * t + 2 * Real.sqrt c * Real.sqrt t = c / g - (g * Real.sqrt t - Real.sqrt c)^2 / g := by
  rw [← sub_div]
  apply (eq_div_iff hg).mpr
  have hs : (g*Real.sqrt t-Real.sqrt c)^2 =
      g^2*t-2*g*Real.sqrt t*Real.sqrt c+c := by
    rw [sub_sq, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hc]
    ring
  rw [hs]
  ring

/-- Quantitative matrix extension: retain the nonnegative completed-square leakage penalty. -/
theorem projection_block_gap_with_slack [DecidableEq m] [DecidableEq n]
    {R : Matrix (m ⊕ n) (m ⊕ n) ℂ}
    (hR : R.IsHermitian) (hid : R * R = R) (htrace : rTr R = Fintype.card m)
    (H0 : Matrix m m ℂ) (C : Matrix m n ℂ) (H1 : Matrix n n ℂ)
    (α β : ℝ) (hgap : β < α) (h0 : (H0 - α • (1 : Matrix m m ℂ)).PosSemidef)
    (h1 : (β • (1 : Matrix n n ℂ) - H1).PosSemidef) :
    rTr (R * fromBlocks H0 C Cᴴ H1) ≤
      rTr H0 + HSsq C / (α - β) -
        ((α - β) * Real.sqrt (rTr R.toBlocks₂₂) - Real.sqrt (HSsq C))^2 / (α - β) := by
  have hb := projection_block_gap hR hid htrace H0 C H1 α β h0 h1
  rw [gap_square_identity (α-β) (HSsq C) (rTr R.toBlocks₂₂)
    (sub_pos.mpr hgap).ne' (HSsq_nonneg C) (projection_leakage_nonneg hR hid)] at hb
  linarith

/-- Saturation of the coarse block-gap bound forces a specific actual projection leakage. -/
theorem projection_block_gap_saturation [DecidableEq m] [DecidableEq n]
    {R : Matrix (m ⊕ n) (m ⊕ n) ℂ}
    (hR : R.IsHermitian) (hid : R * R = R) (htrace : rTr R = Fintype.card m)
    (H0 : Matrix m m ℂ) (C : Matrix m n ℂ) (H1 : Matrix n n ℂ)
    (α β : ℝ) (hgap : β < α) (h0 : (H0 - α • (1 : Matrix m m ℂ)).PosSemidef)
    (h1 : (β • (1 : Matrix n n ℂ) - H1).PosSemidef)
    (hsat : rTr (R * fromBlocks H0 C Cᴴ H1) = rTr H0 + HSsq C / (α - β)) :
    rTr R.toBlocks₂₂ = HSsq C / (α - β)^2 := by
  have hb := projection_block_gap_with_slack hR hid htrace H0 C H1 α β hgap h0 h1
  rw [hsat] at hb
  have hg := sub_pos.mpr hgap
  have hsqle : ((α-β)*Real.sqrt (rTr R.toBlocks₂₂)-Real.sqrt (HSsq C))^2 ≤ 0 := by
    have hd : ((α-β)*Real.sqrt (rTr R.toBlocks₂₂)-Real.sqrt (HSsq C))^2/(α-β) ≤ 0 := by linarith
    simpa using (div_le_iff₀ hg).mp hd
  have he : (α-β)*Real.sqrt (rTr R.toBlocks₂₂)=Real.sqrt (HSsq C) := by
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsqle (sq_nonneg _)))
  have he2 := congrArg (fun x : ℝ => x^2) he
  rw [mul_pow, Real.sq_sqrt (projection_leakage_nonneg hR hid),
    Real.sq_sqrt (HSsq_nonneg C)] at he2
  apply (eq_div_iff (pow_ne_zero 2 hg.ne')).mpr
  nlinarith

/-- Actual spectral projection selecting a finite set of matrix eigenvectors. -/
noncomputable def spectralProjection [DecidableEq p] {H : Matrix p p ℂ}
    (hH : H.IsHermitian) (S : Finset p) : Matrix p p ℂ :=
  Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
    (diagonal fun i => if i∈S then 1 else 0)

theorem spectralProjection_hermitian [DecidableEq p] {H : Matrix p p ℂ}
    (hH : H.IsHermitian) (S : Finset p) : (spectralProjection hH S).IsHermitian := by
  have hd : (diagonal fun i => if i∈S then (1:ℂ) else 0).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ if i∈S then 1 else 0
    split_ifs <;> simp
  have hp : (spectralProjection hH S).PosSemidef := by
    simpa [spectralProjection, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hd.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix p p ℂ)
  exact hp.isHermitian

theorem spectralProjection_idempotent [DecidableEq p] {H : Matrix p p ℂ}
    (hH : H.IsHermitian) (S : Finset p) :
    spectralProjection hH S * spectralProjection hH S = spectralProjection hH S := by
  unfold spectralProjection
  rw [← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  change (if i∈S then (1:ℂ) else 0)*(if i∈S then (1:ℂ) else 0) = if i∈S then 1 else 0
  split_ifs <;> simp

theorem spectralProjection_trace [DecidableEq p] {H : Matrix p p ℂ}
    (hH : H.IsHermitian) (S : Finset p) : rTr (spectralProjection hH S) = S.card := by
  unfold spectralProjection rTr
  rw [Matrix.trace_map]
  simp [trace_diagonal]

theorem spectralProjection_trace_mul [DecidableEq p] {H : Matrix p p ℂ}
    (hH : H.IsHermitian) (S : Finset p) :
    rTr (spectralProjection hH S * H) = ∑ i∈S, hH.eigenvalues i := by
  rw [spectralProjection]
  conv_lhs => arg 1; arg 2; rw [hH.spectral_theorem]
  rw [← map_mul, diagonal_mul_diagonal]
  unfold rTr
  rw [Matrix.trace_map]
  simp [trace_diagonal, Function.comp_apply]

/-- Any r selected actual eigenvalues satisfy the generic gap estimate. -/
theorem eigenvalue_subset_block_gap [DecidableEq m] [DecidableEq n]
    (H0 : Matrix m m ℂ) (C : Matrix m n ℂ) (H1 : Matrix n n ℂ)
    (hH : (fromBlocks H0 C Cᴴ H1).IsHermitian) (S : Finset (m ⊕ n))
    (hcard : S.card = Fintype.card m) (α β : ℝ) (hgap : β < α)
    (h0 : (H0 - α • (1 : Matrix m m ℂ)).PosSemidef)
    (h1 : (β • (1 : Matrix n n ℂ) - H1).PosSemidef) :
    (∑ i∈S, hH.eigenvalues i) ≤ rTr H0 + HSsq C / (α - β) := by
  rw [← spectralProjection_trace_mul hH S]
  apply projection_block_gap_uniform (spectralProjection_hermitian hH S)
    (spectralProjection_idempotent hH S) _ H0 C H1 α β hgap h0 h1
  rw [spectralProjection_trace, hcard]

/-- Embed the first r sorted spectral indices into the matrix's eigenbasis index type. -/
noncomputable def firstEigenEmbedding (p : Type*) [Fintype p] (r : ℕ)
    (hr : r ≤ Fintype.card p) : Fin r ↪ p where
  toFun i := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p)))
    ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  inj' := by
    intro i j h
    have hv := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))).injective h
    exact Fin.ext (congrArg (fun x : Fin (Fintype.card p) => x.val) hv)

/-- The first `r` indices in the sorted eigenvalue order. -/
noncomputable def firstEigenSet (p : Type*) [Fintype p] (r : ℕ)
    (hr : r ≤ Fintype.card p) : Finset p := Finset.univ.map (firstEigenEmbedding p r hr)

theorem firstEigenSet_card (p : Type*) [Fintype p] (r : ℕ)
    (hr : r ≤ Fintype.card p) : (firstEigenSet p r hr).card = r := by
  simp [firstEigenSet]

/-- Ky Fan r-sum is defined as the first r actual descending matrix eigenvalues. -/
noncomputable def kyFan [DecidableEq p] {H : Matrix p p ℂ} (hH : H.IsHermitian)
    (r : ℕ) (hr : r ≤ Fintype.card p) : ℝ :=
  ∑ i : Fin r, hH.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt hr⟩

theorem firstEigenSet_sum [DecidableEq p] {H : Matrix p p ℂ} (hH : H.IsHermitian)
    (r : ℕ) (hr : r ≤ Fintype.card p) :
    (∑ i∈firstEigenSet p r hr, hH.eigenvalues i) = kyFan hH r hr := by
  simp only [firstEigenSet, Finset.sum_map, kyFan]
  apply Finset.sum_congr rfl
  intro i hi
  change hH.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p)))
    ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) = hH.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  unfold Matrix.IsHermitian.eigenvalues
  rw [Equiv.symm_apply_apply]

/-- Actual generic Ky Fan block-gap theorem, instantiated with a proved spectral projection. -/
theorem kyFan_block_gap [DecidableEq m] [DecidableEq n]
    (H0 : Matrix m m ℂ) (C : Matrix m n ℂ) (H1 : Matrix n n ℂ)
    (hH : (fromBlocks H0 C Cᴴ H1).IsHermitian)
    (hr : Fintype.card m ≤ Fintype.card (m ⊕ n)) (α β : ℝ) (hgap : β < α)
    (h0 : (H0 - α • (1 : Matrix m m ℂ)).PosSemidef)
    (h1 : (β • (1 : Matrix n n ℂ) - H1).PosSemidef) :
    kyFan hH (Fintype.card m) hr ≤ rTr H0 + HSsq C / (α - β) := by
  rw [← firstEigenSet_sum hH (Fintype.card m) hr]
  exact eigenvalue_subset_block_gap H0 C H1 hH
    (firstEigenSet (m ⊕ n) (Fintype.card m) hr)
    (firstEigenSet_card _ _ _) α β hgap h0 h1

/-- A coisometry produces an actual rank-r orthogonal projection on the larger space. -/
theorem coisometry_projection [DecidableEq m]
    (Q : Matrix m n ℂ) (hQ : Q * Qᴴ = 1) :
    (Qᴴ * Q).IsHermitian ∧ (Qᴴ * Q) * (Qᴴ * Q) = Qᴴ * Q ∧ rTr (Qᴴ * Q) = Fintype.card m := by
  refine ⟨isHermitian_conjTranspose_mul_self Q, ?_, ?_⟩
  · calc
      (Qᴴ*Q)*(Qᴴ*Q)=Qᴴ*(Q*Qᴴ)*Q := by simp only [Matrix.mul_assoc]
      _=Qᴴ*Q := by rw [hQ, Matrix.mul_one]
  · rw [rTr_mul_comm, hQ, rTr_one]

/-- Concrete coisometry trace-deficit budget, avoiding trace rearrangement entirely. -/
theorem coisometry_trace_budget [DecidableEq m] [DecidableEq n]
    (Q : Matrix m n ℂ) (hQ : Q * Qᴴ = 1) (H : Matrix m m ℂ)
    (W : Matrix n n ℂ) (d l : ℝ) (hl : 0 ≤ l)
    (hH : (H - l • (1 : Matrix m m ℂ)).PosSemidef) (hW : W.PosSemidef)
    (hD : (d • (1 : Matrix n n ℂ) - W).PosSemidef) :
    l * (d * (Fintype.card m) - rTr W) ≤ rTr ((d • (1 : Matrix n n ℂ) - W) * (Qᴴ * H * Q)) := by
  have hp := coisometry_projection Q hQ
  have hP : (Qᴴ*Q).PosSemidef := posSemidef_conjTranspose_mul_self Q
  have hPc := complement_projection_posSemidef hp.1 hp.2.1
  have hw := rTr_mul_nonneg hW hPc
  simp only [mul_sub, mul_one, rTr_sub] at hw
  have hc := hH.conjTranspose_mul_mul_same Q
  have he : Qᴴ*(H-l•(1 : Matrix m m ℂ))*Q=Qᴴ*H*Q-l•(Qᴴ*Q) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [he] at hc
  have hb := rTr_mul_nonneg hD hc
  simp only [mul_sub, Matrix.mul_smul, rTr_sub, rTr_smul] at hb
  have ht : rTr ((d•(1 : Matrix n n ℂ)-W)*(Qᴴ*Q)) =
      d*(Fintype.card m)-rTr (W*(Qᴴ*Q)) := by
    rw [sub_mul, Matrix.smul_mul, one_mul, rTr_sub, rTr_smul, hp.2.2]
  rw [ht] at hb
  have hh := mul_le_mul_of_nonneg_left hw hl
  linarith

/-- A unit trace budget bounds every nonnegative Loewner lower eigenvalue. -/
theorem coisometry_unit_budget [DecidableEq m] [DecidableEq n]
    (Q : Matrix m n ℂ) (hQ : Q * Qᴴ = 1) (H : Matrix m m ℂ)
    (W : Matrix n n ℂ) (d l h : ℝ) (hl : 0 ≤ l) (hh : 0 < h)
    (hH : (H - l • (1 : Matrix m m ℂ)).PosSemidef) (hW : W.PosSemidef)
    (hD : (d • (1 : Matrix n n ℂ) - W).PosSemidef)
    (hdeficit : h ≤ d * (Fintype.card m) - rTr W)
    (hbudget : rTr ((d • (1 : Matrix n n ℂ) - W) * (Qᴴ * H * Q)) = 1) : l ≤ 1 / h := by
  have hb := coisometry_trace_budget Q hQ H W d l hl hH hW hD
  rw [hbudget] at hb
  apply (le_div_iff₀ hh).mpr
  exact (mul_le_mul_of_nonneg_left hdeficit hl).trans hb

/-- Positive-definite Gram normalization produces a genuine coisometry and preserves the Gram. -/
theorem gram_coisometry_factorization [DecidableEq m]
    (C : Matrix m n ℂ) (hH : (C * Cᴴ).PosDef) :
    ∃ Q : Matrix m n ℂ, Q * Qᴴ = 1 ∧ Qᴴ * (C * Cᴴ) * Q = Cᴴ * C := by
  let H := C*Cᴴ
  let S := CFC.sqrt H
  have hS : S.IsHermitian := (CFC.sqrt_nonneg H).posSemidef.isHermitian
  have hsq : S*S=H := by simpa [S, pow_two] using CFC.sq_sqrt H
  have hu : IsUnit (S*S) := hsq.symm ▸ hH.isUnit
  have hSu : IsUnit S := ((Commute.refl S).isUnit_mul_iff.mp hu).1
  let := hSu.invertible
  have hSi : S⁻¹.IsHermitian := hS.inv
  have hcore : S⁻¹*H*S⁻¹=1 := by
    rw [← hsq]
    simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
      Matrix.mul_one]
  let Q := S⁻¹*C
  refine ⟨Q, ?_, ?_⟩
  · change (S⁻¹*C)*(S⁻¹*C)ᴴ=1
    rw [conjTranspose_mul, hSi.eq]
    calc
      (S⁻¹*C)*(Cᴴ*S⁻¹)=S⁻¹*(C*Cᴴ)*S⁻¹ := by simp only [Matrix.mul_assoc]
      _=1 := hcore
  · change (S⁻¹*C)ᴴ*H*(S⁻¹*C)=Cᴴ*C
    rw [conjTranspose_mul, hSi.eq]
    calc
      (Cᴴ*S⁻¹)*H*(S⁻¹*C)=Cᴴ*(S⁻¹*H*S⁻¹)*C := by simp only [Matrix.mul_assoc]
      _=Cᴴ*C := by rw [hcore, Matrix.mul_one]

/-- The lower-eigenvalue trace-deficit bound for an actual rectangular matrix. -/
theorem gram_unit_trace_deficit [DecidableEq m] [DecidableEq n]
    (C : Matrix m n ℂ) (hCC : (C * Cᴴ).PosDef)
    (W : Matrix n n ℂ) (d l h : ℝ) (hl : 0 ≤ l) (hh : 0 < h)
    (hH : (C * Cᴴ - l • (1 : Matrix m m ℂ)).PosSemidef) (hW : W.PosSemidef)
    (hD : (d • (1 : Matrix n n ℂ) - W).PosSemidef)
    (hdeficit : h ≤ d * (Fintype.card m) - rTr W)
    (hbudget : rTr ((d • (1 : Matrix n n ℂ) - W) * (Cᴴ * C)) = 1) : l ≤ 1 / h := by
  obtain ⟨Q, hQ, hfactor⟩ := gram_coisometry_factorization C hCC
  apply coisometry_unit_budget Q hQ (C*Cᴴ) W d l h hl hh hH hW hD hdeficit
  rw [hfactor]
  exact hbudget

/-- Actual inverse compression along a rectangular embedding. -/
noncomputable def inverseCompression [DecidableEq n] (A : Matrix n n ℂ)
    (J : Matrix n m ℂ) : Matrix m m ℂ := Jᴴ*A⁻¹*J

theorem inverseCompression_posDef [DecidableEq n] (A : Matrix n n ℂ)
    (J : Matrix n m ℂ) (hA : A.PosDef) (hJ : Function.Injective J.mulVec) :
    (inverseCompression A J).PosDef := hA.inv.conjTranspose_mul_mul_same hJ

/-- Exact generic inverse-compression minorant, proved by two genuine Schur complements. -/
theorem inverseCompression_minorant [DecidableEq m] [DecidableEq n]
    (A : Matrix n n ℂ) (J : Matrix n m ℂ) (hA : A.PosDef)
    (hJ : Function.Injective J.mulVec) :
    (A - J * (inverseCompression A J)⁻¹ * Jᴴ).PosSemidef := by
  have hG := inverseCompression_posDef A J hA hJ
  let := hA.isUnit.invertible
  let := hG.isUnit.invertible
  have hb : (fromBlocks A J Jᴴ (inverseCompression A J)).PosSemidef := by
    apply (PosDef.fromBlocks₁₁ J (inverseCompression A J) hA).mpr
    change (Jᴴ*A⁻¹*J-Jᴴ*A⁻¹*J).PosSemidef
    rw [sub_self]
    exact PosSemidef.zero
  exact (PosDef.fromBlocks₂₂ A J hG).mp hb

/-- An actual isometry is injective on column vectors. -/
theorem isometry_mulVec_injective [DecidableEq m] (J : Matrix n m ℂ) (hJ : Jᴴ * J = 1) :
    Function.Injective J.mulVec := by
  intro x y h
  have hh := congrArg (fun z => Jᴴ*ᵥz) h
  simpa only [Matrix.mulVec_mulVec, hJ, one_mulVec] using hh

/-- Isometric form used by the channel shorting construction. -/
theorem isometric_inverseCompression_minorant [DecidableEq m] [DecidableEq n]
    (A : Matrix n n ℂ) (J : Matrix n m ℂ) (hA : A.PosDef) (hJ : Jᴴ * J = 1) :
    (A - J * (inverseCompression A J)⁻¹ * Jᴴ).PosSemidef :=
  inverseCompression_minorant A J hA (isometry_mulVec_injective J hJ)

/-- Singular-safe lower-eigenvalue deficit: positive lower bound itself supplies definiteness. -/
theorem gram_trace_deficit [DecidableEq m] [DecidableEq n]
    (C : Matrix m n ℂ) (W : Matrix n n ℂ) (d l h : ℝ) (hl : 0 ≤ l) (hh : 0 < h)
    (hH : (C * Cᴴ - l • (1 : Matrix m m ℂ)).PosSemidef) (hW : W.PosSemidef)
    (hD : (d • (1 : Matrix n n ℂ) - W).PosSemidef)
    (hdeficit : h ≤ d * (Fintype.card m) - rTr W)
    (hbudget : rTr ((d • (1 : Matrix n n ℂ) - W) * (Cᴴ * C)) = 1) : l ≤ 1 / h := by
  rcases eq_or_lt_of_le hl with hzero | hpos
  · rw [← hzero]
    positivity
  · have hCC : (C*Cᴴ).PosDef := by
      have hI : (l•(1 : Matrix m m ℂ)).PosDef := PosDef.one.smul hpos
      simpa only [sub_add_cancel] using PosDef.posSemidef_add hH hI
    exact gram_unit_trace_deficit C hCC W d l h hl hh hH hW hD hdeficit hbudget

/-- Convert actual spectral lower bounds to Loewner bounds by unitary diagonalization. -/
theorem spectral_lower_bound [DecidableEq m] {H : Matrix m m ℂ}
    (hH : H.IsHermitian) (l : ℝ) (hl : ∀ i, l ≤ hH.eigenvalues i) :
    (H - l • (1 : Matrix m m ℂ)).PosSemidef := by
  let U := hH.eigenvectorUnitary
  have hdiag : (diagonal (fun i => (hH.eigenvalues i : ℂ))-l•(1 : Matrix m m ℂ)).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    apply Complex.nonneg_iff.mpr
    constructor
    · simpa [Complex.real_smul] using sub_nonneg.mpr (hl i)
    · simp
  have he : H-l•(1 : Matrix m m ℂ) = Unitary.conjStarAlgAut ℂ _ U
      (diagonal (fun i => (hH.eigenvalues i : ℂ))-l•(1 : Matrix m m ℂ)) := by
    have hcast : l•(1 : Matrix m m ℂ) = (l : ℂ)•(1 : Matrix m m ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hcast, map_sub, map_smul, map_one]
    change H-(l : ℂ)•(1 : Matrix m m ℂ) =
      Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ hH.eigenvalues))-(l : ℂ)•(1 : Matrix m m ℂ)
    rw [← hH.spectral_theorem]
  rw [he]
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same (U : Matrix m m ℂ)

/-- An actual Gram matrix has an eigenvalue at most the inverse trace deficit. -/
theorem gram_has_small_eigenvalue [DecidableEq m] [DecidableEq n] [Nonempty m]
    (C : Matrix m n ℂ) (W : Matrix n n ℂ) (d h : ℝ) (hh : 0 < h)
    (hW : W.PosSemidef) (hD : (d • (1 : Matrix n n ℂ) - W).PosSemidef)
    (hdeficit : h ≤ d * (Fintype.card m) - rTr W)
    (hbudget : rTr ((d • (1 : Matrix n n ℂ) - W) * (Cᴴ * C)) = 1) :
    ∃ i, (isHermitian_mul_conjTranspose_self C).eigenvalues i ≤ 1 / h := by
  let hH := isHermitian_mul_conjTranspose_self C
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  have hlow : ∀ j, hH.eigenvalues i≤hH.eigenvalues j := fun j => hmin j (Finset.mem_univ j)
  refine ⟨i, ?_⟩
  exact gram_trace_deficit C W d (hH.eigenvalues i) h
    ((posSemidef_self_mul_conjTranspose C).eigenvalues_nonneg i) hh
    (spectral_lower_bound hH (hH.eigenvalues i) hlow) hW hD hdeficit hbudget

/-- A genuine Loewner effect satisfies P²≤P by positivity of commuting products. -/
theorem effect_square_le [DecidableEq m] (P : Matrix m m ℂ)
    (hP : P.PosSemidef) (hPc : (1 - P).PosSemidef) : (P - P * P).PosSemidef := by
  have hc : Commute P (1-P) := by change P*(1-P)=(1-P)*P; noncomm_ring
  have hp := Commute.mul_nonneg hP.nonneg hPc.nonneg hc
  have he : P*(1-P)=P-P*P := by noncomm_ring
  rw [he] at hp
  exact hp.posSemidef

/-- Actual cross-block effect leakage order, with both blocks tied to the same effect. -/
theorem effect_cross_block_order [DecidableEq m] [DecidableEq n]
    (P : Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (hP : P.PosSemidef) (hPc : (1 - P).PosSemidef) :
    (P.toBlocks₁₁ - P.toBlocks₁₁ * P.toBlocks₁₁ - P.toBlocks₁₂ * P.toBlocks₁₂ᴴ).PosSemidef := by
  have hp := (effect_square_le P hP hPc).submatrix Sum.inl
  change (P-P*P).toBlocks₁₁.PosSemidef at hp
  have he : (P-P*P).toBlocks₁₁=P.toBlocks₁₁-(P*P).toBlocks₁₁ := rfl
  rw [he, block00_mul, block01_star hP.isHermitian] at hp
  simpa only [sub_add_eq_sub_sub] using hp

/-- Frobenius leakage is also controlled for arbitrary actual effects. -/
theorem effect_cross_HSsq_le [DecidableEq m] [DecidableEq n]
    (P : Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (hP : P.PosSemidef) (hPc : (1 - P).PosSemidef) :
    HSsq P.toBlocks₁₂ ≤ rTr (P.toBlocks₁₁ - P.toBlocks₁₁ * P.toBlocks₁₁) := by
  have hp := rTr_nonneg (effect_cross_block_order P hP hPc)
  rw [rTr_sub] at hp
  exact sub_nonneg.mp hp

/-- Ordinary complex finite-vector Cauchy--Schwarz, as a squared absolute sum. -/
theorem complex_sum_CS (x y : m → ℂ) :
    ‖∑ k, star (x k) * y k‖^2 ≤ (∑ k, ‖x k‖^2) * (∑ k, ‖y k‖^2) := by
  have hx : 0≤∑ k, ‖x k‖^2 := by positivity
  have hy : 0≤∑ k, ‖y k‖^2 := by positivity
  have hn : ‖∑ k, star (x k)*y k‖ ≤ Real.sqrt (∑ k, ‖x k‖^2)*Real.sqrt (∑ k, ‖y k‖^2) := by
    calc
      _ ≤ ∑ k, ‖star (x k)*y k‖ := norm_sum_le _ _
      _ = ∑ k, ‖x k‖*‖y k‖ := by simp only [norm_mul, norm_star]
      _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hs := pow_le_pow_left₀ (norm_nonneg (∑ k, star (x k)*y k)) hn 2
  simpa only [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy] using hs

omit [Fintype m] in
/-- Actual PSD entries satisfy squared Cauchy--Schwarz against their diagonal entries. -/
theorem posSemidef_entry_CS [Finite m] (A : Matrix m m ℂ)
    (hA : A.PosSemidef) (i j : m) : ‖A i j‖^2 ≤ (A i i).re * (A j j).re := by
  classical
  let := Fintype.ofFinite m
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hX, star_eq_conjTranspose]
  have he (i : m) : ((Xᴴ*X) i i).re=∑ k, ‖X k i‖^2 := by
    simp [Matrix.mul_apply, conjTranspose_apply, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
  rw [he, he]
  simpa only [Matrix.mul_apply, conjTranspose_apply] using
    complex_sum_CS (fun k => X k i) (fun k => X k j)

/-- The actual PSD cross-block HS square is bounded by the product of diagonal traces. -/
theorem posSemidef_block_HSsq
    (A : Matrix (m ⊕ n) (m ⊕ n) ℂ) (hA : A.PosSemidef) :
    HSsq A.toBlocks₁₂ ≤ rTr A.toBlocks₁₁ * rTr A.toBlocks₂₂ := by
  rw [HSsq_eq_sum]
  calc
    _ ≤ ∑ i : m, ∑ j : n, (A (Sum.inl i) (Sum.inl i)).re*(A (Sum.inr j) (Sum.inr j)).re := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact posSemidef_entry_CS A hA (Sum.inl i) (Sum.inr j)
    _ = _ := by
      simp only [rTr, trace, toBlocks₁₁, toBlocks₂₂, Complex.re_sum,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm

end C003B.BlockGap
