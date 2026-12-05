/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CellObservationUniqueness
public import LeanPool.WeightedClockIdentifiability.PositiveResponse
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Actual physical transfer matrices have polynomial cofactor numerators.
The graph is finite and arbitrary; the rate variables are E × Bool. Evaluation
identities hold at arbitrary real rates, including singular points under Lean's
totalized inverse and division. Positive rates and universal sensor support
supply nonzero denominators, without independent invertibility assumptions.
This is a rationality ingredient, not a branch-factor or genericity theorem. -/

@[expose] public section

namespace CXS6106n.PhysicalTransferPolynomials
open Matrix
open CXS61.PhysicalResponse
open CXS61.PositiveResponse
noncomputable section

variable {E : Type*} [Fintype E] {n : ℕ}

/-- The multivariate polynomial ring in the directed rate coordinates. -/
abbrev RatePolynomial (E : Type*) := MvPolynomial (E × Bool) ℝ

/-- `false` is the forward rate; `true` is the reverse rate. -/
def evaluation (f r : E → ℝ) : RatePolynomial E →+* ℝ :=
  MvPolynomial.eval (fun p => if p.2 then r p.1 else f p.1)

/-- The incidence matrix over the ring of rate polynomials. -/
def symbolicIncidence (src dst : E → Fin (n + 1)) :
    Matrix (Fin (n+1)) E (RatePolynomial E) := fun i e =>
  (if i = dst e then 1 else 0) - (if i = src e then 1 else 0)

/-- The transposed rate matrix with polynomial entries. -/
def symbolicRateTranspose (src dst : E → Fin (n + 1)) :
    Matrix E (Fin (n+1)) (RatePolynomial E) := fun e i =>
  -MvPolynomial.X (e,false) * (if i = src e then 1 else 0) +
    MvPolynomial.X (e,true) * (if i = dst e then 1 else 0)

/-- Actual column-generator convention, made symbolic over a commutative ring. -/
def symbolicGenerator (src dst : E → Fin (n + 1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) (RatePolynomial E) :=
  symbolicIncidence src dst * symbolicRateTranspose src dst

/-- The normalized matrix expression over the rate polynomial ring. -/
def symbolicNormalized (src dst : E → Fin (n + 1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) (RatePolynomial E) :=
  (symbolicGenerator src dst).updateRow 0 (fun _ => 1)

/-- The symbolic generator block on the non-root vertices. -/
def symbolicKilled (src dst : E → Fin (n + 1)) :
    Matrix (Fin n) (Fin n) (RatePolynomial E) :=
  (symbolicGenerator src dst).submatrix Fin.succ Fin.succ

/-- The symbolic incidence matrix with the root row set to zero. -/
def symbolicZeroRootRow (src dst : E → Fin (n + 1)) :
    Matrix (Fin (n+1)) E (RatePolynomial E) :=
  (symbolicIncidence src dst).updateRow 0 (fun _ => 0)

/-- The hidden rows of the symbolic incidence matrix. -/
def symbolicHiddenRows (src dst : E → Fin (n + 1)) :
    Matrix (Fin n) E (RatePolynomial E) :=
  (symbolicIncidence src dst).submatrix Fin.succ id

/-- The hidden columns of the transposed symbolic edge rate matrix. -/
def symbolicHiddenCols (src dst : E → Fin (n + 1)) :
    Matrix E (Fin n) (RatePolynomial E) :=
  (symbolicRateTranspose src dst).submatrix id Fin.succ

/-- The matrix of numerator polynomials for the entries of `A`. -/
def numeratorA (src dst : E → Fin (n + 1)) : Matrix E E (RatePolynomial E) :=
  symbolicRateTranspose src dst * (symbolicNormalized src dst).adjugate *
    symbolicZeroRootRow src dst

/-- The matrix of numerator polynomials for the entries of `B`. -/
def numeratorB (src dst : E → Fin (n + 1)) : Matrix E E (RatePolynomial E) :=
  symbolicHiddenCols src dst * (symbolicKilled src dst).adjugate *
    symbolicHiddenRows src dst

/-- The denominator polynomial in the rational expression for `A`. -/
def denominatorA (src dst : E → Fin (n + 1)) : RatePolynomial E :=
  (symbolicNormalized src dst).det

/-- The denominator polynomial in the rational expression for `B`. -/
def denominatorB (src dst : E → Fin (n + 1)) : RatePolynomial E :=
  (symbolicKilled src dst).det

omit [Fintype E] in
@[simp] theorem evaluation_forward (f r : E → ℝ) (e : E) :
    evaluation f r (MvPolynomial.X (e,false)) = f e := by
  simp [evaluation]

omit [Fintype E] in
@[simp] theorem evaluation_reverse (f r : E → ℝ) (e : E) :
    evaluation f r (MvPolynomial.X (e,true)) = r e := by
  simp [evaluation]

omit [Fintype E] in
@[simp] theorem eval_incidence (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (symbolicIncidence src dst).map (evaluation f r) =
      edgeIncidence src dst (K := ℝ) := by
  ext i e
  by_cases hd : i = dst e <;> by_cases hs : i = src e <;>
    simp [symbolicIncidence, edgeIncidence, Matrix.map_apply, hd, hs]

omit [Fintype E] in
@[simp] theorem eval_rateTranspose (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (symbolicRateTranspose src dst).map (evaluation f r) =
      edgeRateTranspose src dst f r := by
  ext e i
  change evaluation f r (-MvPolynomial.X (e,false) *
    (if i = src e then 1 else 0) + MvPolynomial.X (e,true) *
    (if i = dst e then 1 else 0)) =
      -f e * (if i = src e then 1 else 0) + r e * (if i = dst e then 1 else 0)
  simp only [map_add, map_mul, map_neg, evaluation_forward, evaluation_reverse]
  have hi (p : Prop) [Decidable p] :
      evaluation f r (if p then 1 else 0) = (if p then 1 else 0 : ℝ) := by
    split_ifs <;> simp only [map_one, map_zero]
  rw [hi, hi]

@[simp] theorem eval_generator (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (symbolicGenerator src dst).map (evaluation f r) = rateGenerator src dst f r := by
  rw [symbolicGenerator, Matrix.map_mul, eval_incidence, eval_rateTranspose]
  rfl

@[simp] theorem eval_normalized (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (symbolicNormalized src dst).map (evaluation f r) =
      normalized (rateGenerator src dst f r) := by
  rw [symbolicNormalized, Matrix.map_updateRow, eval_generator]
  simp [normalized, Function.comp_def]

@[simp] theorem eval_killed (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (symbolicKilled src dst).map (evaluation f r) =
      killed (rateGenerator src dst f r) := by
  change ((symbolicGenerator src dst).map (evaluation f r)).submatrix
    Fin.succ Fin.succ = _
  rw [eval_generator]
  rfl

omit [Fintype E] in
@[simp] theorem eval_zeroRootRow (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (symbolicZeroRootRow src dst).map (evaluation f r) =
      zeroRootRow (edgeIncidence src dst (K := ℝ)) := by
  rw [symbolicZeroRootRow, Matrix.map_updateRow, eval_incidence]
  simp [zeroRootRow, Function.comp_def]

omit [Fintype E] in
@[simp] theorem eval_hiddenRows (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (symbolicHiddenRows src dst).map (evaluation f r) =
      hiddenRows (edgeIncidence src dst (K := ℝ)) := by
  change ((symbolicIncidence src dst).map (evaluation f r)).submatrix Fin.succ id = _
  rw [eval_incidence]
  rfl

omit [Fintype E] in
@[simp] theorem eval_hiddenCols (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (symbolicHiddenCols src dst).map (evaluation f r) =
      hiddenCols (edgeRateTranspose src dst f r) := by
  change ((symbolicRateTranspose src dst).map (evaluation f r)).submatrix id Fin.succ = _
  rw [eval_rateTranspose]
  rfl

/-- Cofactor evaluation commutes with the actual normalization matrix. -/
theorem eval_normalized_adjugate (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (symbolicNormalized src dst).adjugate.map (evaluation f r) =
      (normalized (rateGenerator src dst f r)).adjugate := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate,
    RingHom.mapMatrix_apply, eval_normalized]

/-- Cofactor evaluation commutes with the actual killed matrix. -/
theorem eval_killed_adjugate (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (symbolicKilled src dst).adjugate.map (evaluation f r) =
      (killed (rateGenerator src dst f r)).adjugate := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate,
    RingHom.mapMatrix_apply, eval_killed]

theorem eval_numeratorA (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (numeratorA src dst).map (evaluation f r) =
      edgeRateTranspose src dst f r *
        (normalized (rateGenerator src dst f r)).adjugate *
          zeroRootRow (edgeIncidence src dst (K := ℝ)) := by
  simp only [numeratorA, Matrix.map_mul, eval_rateTranspose,
    eval_normalized_adjugate, eval_zeroRootRow]

theorem eval_numeratorB (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (numeratorB src dst).map (evaluation f r) =
      hiddenCols (edgeRateTranspose src dst f r) *
        (killed (rateGenerator src dst f r)).adjugate *
          hiddenRows (edgeIncidence src dst (K := ℝ)) := by
  simp only [numeratorB, Matrix.map_mul, eval_hiddenCols,
    eval_killed_adjugate, eval_hiddenRows]

@[simp] theorem eval_denominatorA (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    evaluation f r (denominatorA src dst) =
      (normalized (rateGenerator src dst f r)).det := by
  rw [denominatorA, RingHom.map_det, RingHom.mapMatrix_apply, eval_normalized]

@[simp] theorem eval_denominatorB (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    evaluation f r (denominatorB src dst) =
      (killed (rateGenerator src dst f r)).det := by
  rw [denominatorB, RingHom.map_det, RingHom.mapMatrix_apply, eval_killed]

/-- No unit premise is needed: both inverse and division are totalized. -/
theorem inverse_sandwich_cofactor {H I J : Type*} [Fintype H] [DecidableEq H]
    (V : Matrix I H ℝ) (M : Matrix H H ℝ) (U : Matrix H J ℝ) (i : I) (j : J) :
    (V * M⁻¹ * U) i j = (V * M.adjugate * U) i j / M.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

variable [DecidableEq E]

omit [DecidableEq E] in
/-- The exact frozen physical A matrix is represented by polynomial cofactors
at every real rate assignment. Singular values use totalized division. -/
theorem physicalA_cofactor (src dst : E → Fin (n + 1)) (f r : E → ℝ) (e g : E) :
    CellObservationUniqueness.physicalA src dst f r e g =
      evaluation f r (numeratorA src dst e g) /
        evaluation f r (denominatorA src dst) := by
  have hn := congrFun (congrFun (eval_numeratorA src dst f r) e) g
  change evaluation f r (numeratorA src dst e g) = _ at hn
  rw [hn, eval_denominatorA]
  exact inverse_sandwich_cofactor _ _ _ e g

omit [DecidableEq E] in
/-- The exact frozen physical B matrix is represented by polynomial cofactors
at every real rate assignment. Singular values use totalized division. -/
theorem physicalB_cofactor (src dst : E → Fin (n + 1)) (f r : E → ℝ) (e g : E) :
    CellObservationUniqueness.physicalB src dst f r e g =
      evaluation f r (numeratorB src dst e g) /
        evaluation f r (denominatorB src dst) := by
  have hn := congrFun (congrFun (eval_numeratorB src dst f r) e) g
  change evaluation f r (numeratorB src dst e g) = _ at hn
  rw [hn, eval_denominatorB]
  exact inverse_sandwich_cofactor _ _ _ e g

omit [DecidableEq E] in
/-- Positive rates on a known finite graph with a universal sensor make both
polynomial denominators nonzero and identify both actual transfer entries.
No invertibility, rational representation, or transfer equality is assumed. -/
theorem positive_physical_transfer_polynomials (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    evaluation f r (denominatorA src dst) ≠ 0 ∧
    evaluation f r (denominatorB src dst) ≠ 0 ∧
    (∀ e g, CellObservationUniqueness.physicalA src dst f r e g =
      evaluation f r (numeratorA src dst e g) /
        evaluation f r (denominatorA src dst)) ∧
    (∀ e g, CellObservationUniqueness.physicalB src dst f r e g =
      evaluation f r (numeratorB src dst e g) /
        evaluation f r (denominatorB src dst)) := by
  classical
  obtain ⟨hm,hs⟩ := positive_generator_determinants (rateGenerator src dst f r)
    (rateGenerator_positive_sensor src dst f r hf hr hsupport)
  exact ⟨by simpa using hm, by simpa using hs,
    physicalA_cofactor src dst f r, physicalB_cofactor src dst f r⟩

omit [DecidableEq E] in
/-- Actual positive stationary sensor reading, including arbitrary fixed
scalar dilution, is the ratio of the same two evaluated polynomials.
The numerator is the root Cramer cofactor (the killed determinant). -/
theorem positive_sensor_reading_polynomial (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (θ : ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    θ * positiveLaw (rateGenerator src dst f r) 0 =
      θ * (evaluation f r (denominatorB src dst) /
        evaluation f r (denominatorA src dst)) := by
  classical
  have hL := rateGenerator_positive_sensor src dst f r hf hr hsupport
  have hπ := (positiveLaw_stationary_unique _ hL).1
  have hd := (positive_generator_determinants _ hL).1
  rw [eval_denominatorA, eval_denominatorB,
    stationary_root_eq_det_ratio _ _ hπ hd]

end
end CXS6106n.PhysicalTransferPolynomials
