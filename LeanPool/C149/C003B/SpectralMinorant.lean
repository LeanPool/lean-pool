/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Rank-one bounds from matrix eigenpairs

A small eigenvalue supplies a rank-one lower bound for the inverse shorting matrix.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C003B.SpectralMinorant
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The genuine coordinate matrix of the Euclidean rank-one projector. -/
def rankOne (v : κ → ℂ) : Matrix κ κ ℂ := Matrix.vecMulVec v (star v)

omit [Fintype κ] [DecidableEq κ] in
lemma rankOne_posSemidef (v : κ → ℂ) : (rankOne v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

omit [Fintype κ] [DecidableEq κ] in
lemma rankOne_conjTranspose (v : κ → ℂ) : (rankOne v)ᴴ = rankOne v := by
  simp [rankOne]

omit [DecidableEq κ] in
lemma rankOne_idempotent (v : κ → ℂ) (hv : star v ⬝ᵥ v = 1) :
    rankOne v * rankOne v = rankOne v := by
  simp [rankOne, Matrix.vecMulVec_mul_vecMulVec, hv]

omit [DecidableEq κ] in
/-- A PSD operator dominates any nonnegative rank-one coefficient below an
actual eigenvalue, on a Euclidean unit eigenvector. -/
theorem eigenpair_rankOne_minorant {A : Matrix κ κ ℂ} (hA : A.PosSemidef)
    (v : κ → ℂ) (hv : star v ⬝ᵥ v = 1) (ell c : ℝ)
    (heig : A *ᵥ v = ell • v) (_hc : 0 ≤ c) (hcl : c ≤ ell) :
    (A - c • rankOne v).PosSemidef := by
  classical
  let P := rankOne v
  have hP : P.PosSemidef := rankOne_posSemidef v
  have hPP : P * P = P := rankOne_idempotent v hv
  have hPh : Pᴴ = P := rankOne_conjTranspose v
  have hAP : A * P = ell • P := by
    dsimp [P, rankOne]
    rw [Matrix.mul_vecMulVec, heig, Matrix.smul_vecMulVec]
  have hPA : P * A = ell • P := by
    have h := congrArg Matrix.conjTranspose hAP
    simpa only [Matrix.conjTranspose_mul, hPh, hA.isHermitian.eq,
      Matrix.conjTranspose_smul, star_trivial] using h
  have hQ : ((1 - P) * A * (1 - P)).PosSemidef := by
    have hh := hA.mul_mul_conjTranspose_same (1-P)
    simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh] using hh
  have hcoef : (0 : ℝ) ≤ ell-c := sub_nonneg.mpr hcl
  have hsum := hQ.add (hP.smul hcoef)
  have hid : (1-P)*A*(1-P) + (ell-c) • P = A-c • P := by
    simp only [mul_sub, sub_mul, one_mul, mul_one, hAP, hPA,
      smul_mul_assoc, hPP]
    module
  rw [hid] at hsum
  exact hsum

omit [DecidableEq κ] in
lemma euclidean_unit_dot (v : EuclideanSpace ℂ κ) (hv : ‖v‖ = 1) :
    star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct v v,
    inner_self_eq_norm_sq_to_K, hv]
  norm_num


/-- Inverting an actual eigenpair of an invertible positive definite matrix. -/
theorem inverse_eigenpair {A : Matrix κ κ ℂ} (hA : A.PosDef)
    (v : κ → ℂ) (mu : ℝ) (hmu : mu ≠ 0)
    (heig : A *ᵥ v = mu • v) :
    A⁻¹ *ᵥ v = (mu⁻¹ : ℝ) • v := by
  let := hA.isUnit.invertible
  have hh := congrArg (fun w => A⁻¹ *ᵥ w) heig
  rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible,
    Matrix.one_mulVec, Matrix.mulVec_smul] at hh
  have ht := congrArg (fun w => mu⁻¹ • w) hh
  simpa only [smul_smul, inv_mul_cancel₀ hmu, one_smul] using ht.symm

/-- Matrix being inverted in the shorting identity, with R the squared norm. -/
def shortingMatrix (H : Matrix κ κ ℂ) (d q R : ℝ) : Matrix κ κ ℂ :=
  (q*R/d) • (1+H)

omit [Fintype κ] in
lemma shortingMatrix_posDef {H : Matrix κ κ ℂ} (hH : H.PosSemidef)
    {d q R : ℝ} (hd : 0 < d) (hq : 0 < q) (hR : 0 < R) :
    (shortingMatrix H d q R).PosDef := by
  apply (Matrix.PosDef.one.add_posSemidef hH).smul
  exact div_pos (mul_pos hq hR) hd

lemma shortingMatrix_eigenpair {H : Matrix κ κ ℂ}
    (v : κ → ℂ) (ell d q R : ℝ)
    (heig : H *ᵥ v = ell • v) :
    shortingMatrix H d q R *ᵥ v = (q*R/d*(1+ell)) • v := by
  simp only [shortingMatrix, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, heig]
  ext a
  simp only [Pi.smul_apply, Pi.add_apply,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one]
  ring

/-- The exact scalar inequality used after extracting a small actual eigenvalue. -/
lemma shorting_coefficient_le_inverse {d q h R ell : ℝ}
    (hd : 0 < d) (hq : 0 < q) (hh : 0 < h) (hR : 0 < R) (hR1 : R ≤ 1)
    (hell : 0 ≤ ell) (hellh : ell ≤ 1 / h) :
    d*h/(q*(h+1)) ≤ (q*R/d*(1+ell))⁻¹ := by
  have hmu : 0 < q*R/d*(1+ell) :=
    mul_pos (div_pos (mul_pos hq hR) hd) (by linarith)
  have hhp : 0 < h+1 := by linarith
  have hhel : h*ell ≤ 1 := by
    have ht := (le_div_iff₀ hh).mp hellh
    nlinarith
  have hrel : R*(1+ell) ≤ 1+ell := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR1 (by linarith : 0 ≤ 1+ell)
  have hnum : h*R*(1+ell) ≤ h+1 := by
    have ht := mul_le_mul_of_nonneg_left hrel hh.le
    nlinarith
  have hprod : (d*h/(q*(h+1)))*(q*R/d*(1+ell)) ≤ 1 := by
    calc
      (d*h/(q*(h+1)))*(q*R/d*(1+ell)) = h*R*(1+ell)/(h+1) := by
        field_simp
      _ ≤ 1 := (div_le_one hhp).mpr hnum
  have ht := (le_div_iff₀ hmu).mpr hprod
  simpa only [one_div] using ht

/-- Actual small-eigenvalue extraction gives the matrix rank-one minorant.
No rank-one Loewner bound is assumed: it follows from positivity and the
actual eigenvector basis. -/
theorem spectral_shorting_minorant {H : Matrix κ κ ℂ} (hH : H.PosSemidef)
    (i : κ) {d q h R : ℝ} (hd : 0 < d) (hq : 0 < q) (hh : 0 < h)
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hsmall : hH.isHermitian.eigenvalues i ≤ 1 / h) :
    ∃ v : EuclideanSpace ℂ κ, ‖v‖ = 1 ∧
      H *ᵥ WithLp.ofLp v = hH.isHermitian.eigenvalues i • WithLp.ofLp v ∧
      (shortingMatrix H d q R)⁻¹ *ᵥ WithLp.ofLp v =
        ((q*R/d*(1+hH.isHermitian.eigenvalues i))⁻¹ : ℝ) • WithLp.ofLp v ∧
      ((shortingMatrix H d q R)⁻¹ -
        (d*h/(q*(h+1))) • rankOne (WithLp.ofLp v)).PosSemidef := by
  let v := hH.isHermitian.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hH.isHermitian.eigenvectorBasis.norm_eq_one i
  have he : H *ᵥ WithLp.ofLp v = hH.isHermitian.eigenvalues i • WithLp.ofLp v := by
    exact hH.isHermitian.mulVec_eigenvectorBasis i
  have hell : 0 ≤ hH.isHermitian.eigenvalues i := hH.eigenvalues_nonneg i
  have hmu : 0 < q*R/d*(1+hH.isHermitian.eigenvalues i) :=
    mul_pos (div_pos (mul_pos hq hR) hd) (by linarith)
  have hM := shortingMatrix_posDef hH hd hq hR
  have heM := shortingMatrix_eigenpair (WithLp.ofLp v) _ d q R he
  have heinv := inverse_eigenpair hM (WithLp.ofLp v) _ (ne_of_gt hmu) heM
  refine ⟨v, hv, he, heinv, ?_⟩
  apply eigenpair_rankOne_minorant hM.inv.posSemidef (WithLp.ofLp v)
    (euclidean_unit_dot v hv) _ _
  · exact heinv
  · exact (div_pos (mul_pos hd hh) (mul_pos hq (by linarith))).le
  · exact shorting_coefficient_le_inverse hd hq hh hR hR1 hell hsmall



/-- The positivity guards imply ordinary invertibility, so no singular inverse
is used in the extraction. -/
lemma shortingMatrix_isUnit {H : Matrix κ κ ℂ} (hH : H.PosSemidef)
    {d q R : ℝ} (hd : 0 < d) (hq : 0 < q) (hR : 0 < R) :
    IsUnit (shortingMatrix H d q R) :=
  (shortingMatrix_posDef hH hd hq hR).isUnit

/-- Direct interface for the genuine resolvent G, using its derived identity. -/
theorem resolvent_shorting_minorant {H G : Matrix κ κ ℂ}
    (hH : H.PosSemidef) (i : κ) {d q h R : ℝ}
    (hd : 0 < d) (hq : 0 < q) (hh : 0 < h) (hR : 0 < R) (hR1 : R ≤ 1)
    (hsmall : hH.isHermitian.eigenvalues i ≤ 1 / h) (hG : d • G = 1 + H) :
    ((q*R) • G).PosDef ∧ IsUnit ((q*R) • G) ∧
      ∃ v : EuclideanSpace ℂ κ, ‖v‖ = 1 ∧
        (((q*R) • G)⁻¹ - (d*h/(q*(h+1))) • rankOne (WithLp.ofLp v)).PosSemidef := by
  have hEq : shortingMatrix H d q R = (q*R) • G := by
    rw [shortingMatrix, ← hG, smul_smul, div_mul_cancel₀ _ (ne_of_gt hd)]
  have hM : ((q*R) • G).PosDef := hEq ▸ shortingMatrix_posDef hH hd hq hR
  refine ⟨hM, hM.isUnit, ?_⟩
  obtain ⟨v, hv, _, _, hmin⟩ := spectral_shorting_minorant hH i hd hq hh hR hR1 hsmall
  exact ⟨v, hv, hEq ▸ hmin⟩


end C003B.SpectralMinorant
