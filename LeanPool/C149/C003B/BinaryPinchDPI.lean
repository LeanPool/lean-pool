/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.TracialBinaryCQ
public import LeanPool.C149.C149.CQUmegakiLoss

/-!
# Data processing under binary pinching

Compression of the arithmetic resolvent yields BKM and relative entropy comparisons
for positive-definite matrices.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
namespace C003B.BinaryPinchDPI
open QuantumEntropy TracialBinaryCQ ArithmeticResolvent UmegakiHessian
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma real_inner_symm {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
  rw [star_dotProduct]
  simp

/-- Completing the square for a positive operator, at an actual solution of
M u=x. The only condition on the trial vector is the displayed stationary
quadratic identity; no data processing or inverse monotonicity is assumed. -/
lemma variational_quadratic {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (x u y : ι → ℂ)
    (hu : M *ᵥ u = x)
    (hy : (star x ⬝ᵥ y).re = (star y ⬝ᵥ (M *ᵥ y)).re) :
    (star x ⬝ᵥ y).re ≤ (star x ⬝ᵥ u).re := by
  have hcross : star u ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← hM.isHermitian.eq, ← star_mulVec, hu]
  have hp := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (u-y))).1
  simp only [mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, hu,
    hcross, Complex.sub_re] at hp
  rw [real_inner_symm u x, real_inner_symm y x] at hp
  linarith

/-- Matrix of the left and right arithmetic operator in vectorized coordinates. -/
def hsArithmetic (R : Matrix n n ℂ) (t : ℝ) : Matrix (n × n) (n × n) ℂ :=
  (1-t) • ((1 : Matrix n n ℂ)ᵀ ⊗ₖ R) + t • (Rᵀ ⊗ₖ (1 : Matrix n n ℂ))

lemma hsArithmetic_vec (R X : Matrix n n ℂ) (t : ℝ) :
    hsArithmetic R t *ᵥ vec X = vec (arithmetic R t X) := by
  simp only [hsArithmetic, add_mulVec, smul_mulVec,
    Matrix.kronecker_mulVec_vec, transpose_transpose, mul_one, one_mul,
    arithmetic, vec_add, vec_smul]
  rfl

omit [Fintype n] in
lemma hsArithmetic_posDef {R : Matrix n n ℂ} (hR : R.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (hsArithmetic R t).PosDef := by
  have hL : ((1 : Matrix n n ℂ)ᵀ ⊗ₖ R).PosDef := by
    simpa using Matrix.PosDef.one.kronecker hR
  have hRt : (Rᵀ ⊗ₖ (1 : Matrix n n ℂ)).PosDef := hR.transpose.kronecker Matrix.PosDef.one
  by_cases hz : t = 0
  · simpa [hsArithmetic,hz] using hL
  · exact Matrix.PosDef.posSemidef_add
      (hL.posSemidef.smul (sub_nonneg.mpr ht.2))
      (hRt.smul (lt_of_le_of_ne ht.1 (Ne.symm hz)))

omit [Fintype n] [DecidableEq n] in
lemma binaryPinch_add (R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryPinch (R+S) = binaryPinch R + binaryPinch S := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [binaryPinch,h]
omit [Fintype n] [DecidableEq n] in
lemma binaryPinch_smul (a : ℝ) (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryPinch (a • R) = a • binaryPinch R := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [binaryPinch,h]
omit [Fintype n] [DecidableEq n] in
lemma binaryPinch_sub (R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryPinch (R-S) = binaryPinch R - binaryPinch S := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [binaryPinch,h]
omit [Fintype n] [DecidableEq n] in
lemma binaryPinch_idem (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryPinch (binaryPinch R) = binaryPinch R := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [binaryPinch,h]
omit [Fintype n] [DecidableEq n] in
lemma binaryPinch_isHermitian {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ}
    (hR : R.IsHermitian) : (binaryPinch R).IsHermitian := by
  ext i j
  by_cases h : i.1 = j.1
  · simpa only [binaryPinch,conjTranspose_apply,ite_eq_left h,ite_eq_left h.symm] using
      congrFun (congrFun hR.eq i) j
  · simp [binaryPinch,conjTranspose_apply,h,Ne.symm h]
omit [DecidableEq n] in
lemma trace_binaryPinch (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    Matrix.trace (binaryPinch R) = Matrix.trace R := by
  simp [Matrix.trace,Matrix.diag,binaryPinch]

/-- The literal unitary sign of the measured label. -/
def labelSign : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  diagonal fun i => if i.1 = 0 then 1 else -1
omit [Fintype n] in
lemma labelSign_isHermitian : (labelSign (n:=n)).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  change star (if i.1 = 0 then (1:ℂ) else -1) = (if i.1 = 0 then (1:ℂ) else -1)
  split_ifs <;> simp
lemma labelSign_square : labelSign (n:=n) * labelSign = 1 := by
  rw [labelSign,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  ext i
  by_cases h : i.1 = 0 <;> simp [h]
lemma labelSign_isUnit : IsUnit (labelSign (n:=n)) :=
  isUnit_iff_exists_inv.mpr ⟨labelSign,labelSign_square⟩
lemma binaryPinch_average (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryPinch R = (1/2:ℝ) • (R + labelSign * R * (labelSign (n:=n))ᴴ) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;>
    simp [binaryPinch,labelSign,diagonal_mul,mul_diagonal,
      Complex.real_smul] <;> ring
omit [Fintype n] [DecidableEq n] in
lemma binaryPinch_posDef [Finite n] {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : R.PosDef) :
    (binaryPinch R).PosDef := by
  classical
  let _ := Fintype.ofFinite n
  rw [binaryPinch_average]
  exact (hR.add (labelSign_isUnit.posDef_star_right_conjugate_iff.mpr hR)).smul (by norm_num)

omit [DecidableEq n] in
/-- The entrywise pinching is an orthogonal projection for the actual HS pairing. -/
lemma binaryPinch_pairing (X Y : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    star (vec X) ⬝ᵥ vec (binaryPinch Y) = star (vec (binaryPinch X)) ⬝ᵥ vec Y := by
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases h : j.1 = i.1 <;> simp [binaryPinch,vec,h]

omit [DecidableEq n] in
/-- Compression of the arithmetic left/right operator to measured diagonal
blocks is exactly the arithmetic operator of the pinched reference. -/
lemma binaryPinch_arithmetic (R Y : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (t : ℝ) :
    binaryPinch (arithmetic R t (binaryPinch Y)) =
      arithmetic (binaryPinch R) t (binaryPinch Y) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;>
    simp [binaryPinch,arithmetic,Matrix.mul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two,Matrix.smul_apply]

omit [DecidableEq n] in
lemma binaryPinch_arithmetic_pinched (R Y : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (t : ℝ) :
    binaryPinch (arithmetic (binaryPinch R) t Y) =
      arithmetic (binaryPinch R) t (binaryPinch Y) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;>
    simp [binaryPinch,arithmetic,Matrix.mul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two,Matrix.smul_apply]

lemma faithfulResolvent_binaryPinch {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ}
    (hR : R.PosDef) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryPinch (faithfulResolvent (binaryPinch R) (binaryPinch_posDef hR) t (binaryPinch X)) =
      faithfulResolvent (binaryPinch R) (binaryPinch_posDef hR) t (binaryPinch X) := by
  apply (arithmetic_bijective (binaryPinch R) (binaryPinch_posDef hR) t ht).1
  rw [← binaryPinch_arithmetic_pinched, arithmetic_faithfulResolvent _ _ t ht,
    binaryPinch_idem]


/-- Actual inverse-arithmetic trace pairing contracts under binary pinching,
for every faithful reference and every Hermitian tangent. -/
theorem binaryPinch_resolvent_pairing_le
    {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : R.PosDef)
    (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (hX : X.IsHermitian)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PositiveTrace.rTr (binaryPinch X * faithfulResolvent (binaryPinch R)
      (binaryPinch_posDef hR) t (binaryPinch X)) ≤
    PositiveTrace.rTr (X * faithfulResolvent R hR t X) := by
  let Y := faithfulResolvent (binaryPinch R) (binaryPinch_posDef hR) t (binaryPinch X)
  have hY : binaryPinch Y = Y := faithfulResolvent_binaryPinch hR t ht X
  have hcomp : binaryPinch (arithmetic R t Y) = binaryPinch X := by
    calc
      _ = binaryPinch (arithmetic R t (binaryPinch Y)) := by rw [hY]
      _ = arithmetic (binaryPinch R) t (binaryPinch Y) := binaryPinch_arithmetic R Y t
      _ = binaryPinch X := by rw [hY]; exact arithmetic_faithfulResolvent _ _ t ht _
  have hlin : star (vec X) ⬝ᵥ vec Y = star (vec (binaryPinch X)) ⬝ᵥ vec Y := by
    nth_rw 1 [← hY]
    rw [binaryPinch_pairing]
  have hstat : (star (vec X) ⬝ᵥ vec Y).re =
      (star (vec Y) ⬝ᵥ (hsArithmetic R t *ᵥ vec Y)).re := by
    rw [hsArithmetic_vec, hlin, real_inner_symm]
    rw [← hcomp, binaryPinch_pairing, hY]
  have hu : hsArithmetic R t *ᵥ vec (faithfulResolvent R hR t X) = vec X := by
    rw [hsArithmetic_vec, arithmetic_faithfulResolvent R hR t ht X]
  have h := variational_quadratic (hsArithmetic R t) (hsArithmetic_posDef hR ht).posSemidef
    (vec X) (vec (faithfulResolvent R hR t X)) (vec Y) hu hstat
  rw [hlin, star_vec_dotProduct_vec, (binaryPinch_isHermitian hX).eq,
    star_vec_dotProduct_vec, hX.eq] at h
  exact h

/-- Actual BKM quadratic monotonicity, from integration of the proved literal
resolvent comparison. -/
theorem binaryPinch_bkm_le
    {R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hR : R.PosDef)
    (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (hX : X.IsHermitian) :
    C149.PhysicalHS.faithfulBKM (binaryPinch R) (binaryPinch_posDef hR) (binaryPinch X) ≤
      C149.PhysicalHS.faithfulBKM R hR X := by
  have h := intervalIntegral.integral_mono_on zero_le_one
    (C149.PhysicalHS.intervalIntegrable_resolvent_trace _ (binaryPinch_posDef hR) _)
    (C149.PhysicalHS.intervalIntegrable_resolvent_trace R hR X)
    (fun t ht => binaryPinch_resolvent_pairing_le hR X hX t ht)
  simpa only [C149.PhysicalHS.integral_resolvent_trace] using h

omit [Fintype n] [DecidableEq n] in
lemma binaryPinch_affinePath (R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (s : ℝ) :
    binaryPinch (affinePath R (S-R) s) =
      affinePath (binaryPinch R) (binaryPinch S-binaryPinch R) s := by
  simp only [affinePath,binaryPinch_add,binaryPinch_smul,binaryPinch_sub]

/-- Comparison of actual entropy second derivatives along the two faithful
segments; the endpoints need not commute or have equal traces. -/
theorem binaryPinch_pathSecond_le
    (R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (hR : R.PosDef) (hS : S.PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pathSecond (binaryPinch R) (binaryPinch S-binaryPinch R) s ≤
      pathSecond R (S-R) s := by
  have hp := affinePath_posDef R S hR hS s hs
  have hpp := affinePath_posDef (binaryPinch R) (binaryPinch S)
    (binaryPinch_posDef hR) (binaryPinch_posDef hS) s hs
  have h := binaryPinch_bkm_le hp (S-R) (hS.isHermitian.sub hR.isHermitian)
  simp only [binaryPinch_affinePath, binaryPinch_sub] at h
  simpa only [C149.PhysicalHS.faithfulBKM,
    pathSecond, C003B.LogBanachIntegral.compactLogDerivative_apply _ hp,
    C003B.LogBanachIntegral.compactLogDerivative_apply _ hpp] using h

/-- Faithful finite-dimensional Umegaki data processing for literal measured
binary pinching. This is proved from inverse compression and the oriented
entropy path identity, including the trace correction. -/
theorem quantumRelEntropy_binaryPinch_le
    (R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (hR : R.PosDef) (hS : S.PosDef) :
    quantumRelEntropy (binaryPinch R) (binaryPinch S) ≤ quantumRelEntropy R S := by
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (C149.PhysicalHS.weighted_pathSecond_integrable (binaryPinch S) (binaryPinch R)
      (binaryPinch_posDef hS) (binaryPinch_posDef hR))
    (C149.PhysicalHS.weighted_pathSecond_integrable S R hS hR)
    (fun s hs => mul_le_mul_of_nonneg_left
      (binaryPinch_pathSecond_le S R hS hR s hs) (sub_nonneg.mpr hs.2))
  rw [quantumRelEntropy_eq_weighted_integral_add_trace (binaryPinch S) (binaryPinch R)
    (binaryPinch_posDef hS) (binaryPinch_posDef hR),
    quantumRelEntropy_eq_weighted_integral_add_trace S R hS hR]
  have htr : PositiveTrace.rTr (binaryPinch R-binaryPinch S) = PositiveTrace.rTr (R-S) := by
    simp only [PositiveTrace.rTr, Matrix.trace_sub, trace_binaryPinch]
  rw [htr]
  linarith


end C003B.BinaryPinchDPI
