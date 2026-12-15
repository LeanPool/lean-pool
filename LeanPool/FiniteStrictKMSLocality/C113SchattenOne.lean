/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113GKSLChannel
public import Mathlib.Analysis.Matrix.Order

/-! Genuine finite-matrix Schatten 1 quantity and positive trace-preserving
contraction on Hermitian matrices. CFC.abs is the positive square root of
XᴴX. No triangle or contraction estimate is assumed. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- Full trace norm Tr sqrt(XᴴX), as a real nonnegative quantity. -/
def norm (X : Matrix n n ℂ) : ℝ := (Matrix.trace (CFC.abs X)).re

lemma norm_eq_sqrt_trace (X : Matrix n n ℂ) :
    norm X = (Matrix.trace (CFC.sqrt (Xᴴ * X))).re := rfl

lemma trace_conjugate (U : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    Matrix.trace (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U X) = Matrix.trace X := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul]

/-- The genuine square-root trace norm of a Hermitian matrix equals the
sum of absolute real eigenvalues, proved through the actual CFC. -/
theorem norm_eq_sum_abs_eigenvalues {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    norm X = ∑ i, |hX.eigenvalues i| := by
  rw [norm, CFC.abs_eq_cfc_norm X hX.isSelfAdjoint, hX.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Matrix.trace_diagonal,
    Function.comp_def, Real.norm_eq_abs, -Unitary.conjStarAlgAut_apply]

/-- The norm of a difference of positive matrices is bounded by their
traces. The proof diagonalizes A-B and estimates each real diagonal entry. -/
theorem norm_sub_le_trace_add {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    norm (A - B) ≤ (Matrix.trace A).re + (Matrix.trace B).re := by
  let hD := hA.isHermitian.sub hB.isHermitian
  let U := star hD.eigenvectorUnitary
  let A' := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U A
  let B' := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U B
  have hA' : A'.PosSemidef := by
    simpa only [A', Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hA.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  have hB' : B'.PosSemidef := by
    simpa only [B', Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hB.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  have hd : A' - B' = Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by
    simpa [A', B', U, Function.comp_def, Matrix.mul_sub, Matrix.sub_mul] using
      hD.conjStarAlgAut_star_eigenvectorUnitary
  have hpt (i : n) : |hD.eigenvalues i| ≤ (A' i i).re + (B' i i).re := by
    have hai : 0 ≤ (A' i i).re := (RCLike.nonneg_iff.mp hA'.diag_nonneg).1
    have hbi : 0 ≤ (B' i i).re := (RCLike.nonneg_iff.mp hB'.diag_nonneg).1
    have he : (A' i i).re - (B' i i).re = hD.eigenvalues i := by
      simpa only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re]
        using congrArg (fun Y : Matrix n n ℂ => (Y i i).re) hd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    norm (A - B) = ∑ i, |hD.eigenvalues i| := norm_eq_sum_abs_eigenvalues hD
    _ ≤ ∑ i, ((A' i i).re + (B' i i).re) := Finset.sum_le_sum (fun i _ => hpt i)
    _ = (Matrix.trace A').re + (Matrix.trace B').re := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Finset.sum_add_distrib]
    _ = (Matrix.trace A).re + (Matrix.trace B).re := by
      rw [trace_conjugate, trace_conjugate]

/-- Genuine CFC Jordan decomposition of a Hermitian matrix, with exact trace
cost equal to its square-root Schatten norm. -/
theorem jordan_trace {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (X⁺ : Matrix n n ℂ).PosSemidef ∧ (X⁻ : Matrix n n ℂ).PosSemidef ∧
    X⁺ - X⁻ = X ∧ (Matrix.trace X⁺).re + (Matrix.trace X⁻).re = norm X := by
  refine ⟨(CFC.posPart_nonneg X).posSemidef, (CFC.negPart_nonneg X).posSemidef,
    CFC.posPart_sub_negPart X hX.isSelfAdjoint, ?_⟩
  rw [← Complex.add_re, ← Matrix.trace_add, CFC.posPart_add_negPart X hX.isSelfAdjoint]
  rfl

/-- Every actual complex linear positive trace-preserving finite-matrix map
contracts the full square-root trace norm on Hermitian inputs. -/
theorem positive_trace_preserving_contraction
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (hpos : ∀ {Y : Matrix n n ℂ}, Y.PosSemidef → (T Y).PosSemidef)
    (htrace : ∀ Y, Matrix.trace (T Y) = Matrix.trace Y)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) : norm (T X) ≤ norm X := by
  obtain ⟨hP, hQ, hPQ, hcost⟩ := jordan_trace hX
  have he : T X = T X⁺ - T X⁻ := by rw [← map_sub, hPQ]
  rw [he]
  calc
    norm (T X⁺ - T X⁻) ≤ (Matrix.trace (T X⁺)).re + (Matrix.trace (T X⁻)).re :=
      norm_sub_le_trace_add (hpos hP) (hpos hQ)
    _ = norm X := by rw [htrace, htrace, hcost]

theorem norm_nonneg (X : Matrix n n ℂ) : 0 ≤ norm X :=
  (RCLike.nonneg_iff.mp ((CFC.abs_nonneg X).posSemidef.trace_nonneg)).1

@[simp] theorem norm_zero : norm (0 : Matrix n n ℂ) = 0 := by
  simp [norm]

/-- Definiteness on all matrices, rather than just Hermitian ones. -/
@[simp] theorem norm_eq_zero_iff (X : Matrix n n ℂ) : norm X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hpos := (CFC.abs_nonneg X).posSemidef
    have hi : (Matrix.trace (CFC.abs X)).im = 0 :=
      (RCLike.nonneg_iff.mp hpos.trace_nonneg).2
    have hz : Matrix.trace (CFC.abs X) = 0 := Complex.ext h hi
    exact CFC.abs_eq_zero_iff.mp (hpos.trace_eq_zero_iff.mp hz)
  · rintro rfl
    exact norm_zero

/-- Absolute homogeneity of the actual square-root trace on all matrices. -/
theorem norm_smul (z : ℂ) (X : Matrix n n ℂ) : norm (z • X) = ‖z‖ * norm X := by
  simp [norm, CFC.abs_smul, Matrix.trace_smul]

theorem norm_real_smul (z : ℝ) (X : Matrix n n ℂ) : norm (z • X) = |z| * norm X := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal]

/-- The triangle inequality needed for distances between Hermitian matrices,
derived from Jordan decompositions and the spectral PSD-difference bound. -/
theorem norm_add_le {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    norm (X + Y) ≤ norm X + norm Y := by
  obtain ⟨hXP, hXQ, hXpq, hXcost⟩ := jordan_trace hX
  obtain ⟨hYP, hYQ, hYpq, hYcost⟩ := jordan_trace hY
  have he : X + Y = (X⁺ + Y⁺) - (X⁻ + Y⁻) := by
    calc
      X + Y = (X⁺ - X⁻) + (Y⁺ - Y⁻) := congrArg₂ (· + ·) hXpq.symm hYpq.symm
      _ = _ := by abel
  calc
    norm (X + Y) = norm ((X⁺ + Y⁺) - (X⁻ + Y⁻)) := congrArg norm he
    _ ≤ (Matrix.trace (X⁺ + Y⁺)).re + (Matrix.trace (X⁻ + Y⁻)).re :=
      norm_sub_le_trace_add (hXP.add hYP) (hXQ.add hYQ)
    _ = norm X + norm Y := by
      simp only [Matrix.trace_add, Complex.add_re]
      linarith

omit [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] in
theorem positive_preserves_hermitian [Finite n]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (hpos : ∀ {Y : Matrix n n ℂ}, Y.PosSemidef → (T Y).PosSemidef)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) : (T X).IsHermitian := by
  classical
  let := Fintype.ofFinite n
  obtain ⟨hP, hQ, hPQ, _⟩ := jordan_trace hX
  rw [← hPQ, map_sub]
  exact (hpos hP).isHermitian.sub (hpos hQ).isHermitian

/-- Actual blockwise amplification, retaining complex linearity without
imposing a new continuous-linear-map topology on the saved channel. -/
def amplificationLinearMap {m : Type*}
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (n × m) (n × m) ℂ →ₗ[ℂ] Matrix (n × m) (n × m) ℂ where
  toFun := matrixAmplification T
  map_add' X Y := by
    ext a b
    exact congrArg (fun Z : Matrix n n ℂ => Z a.1 b.1) (T.map_add _ _)
  map_smul' z X := by
    ext a b
    exact congrArg (fun Z : Matrix n n ℂ => Z a.1 b.1) (T.map_smul z _)

/-- Every finite ancilla of the already proved actual GKSL CPTP channel
contracts the genuine trace norm on Hermitian matrices. -/
theorem gksl_amplification_contraction [Nonempty n] {k m : Type*}
    [Fintype k] [Fintype m] [DecidableEq m]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) {X : Matrix (n × m) (n × m) ℂ}
    (hX : X.IsHermitian) :
    norm (matrixAmplification (gkslChannel B L t) X) ≤ norm X := by
  exact positive_trace_preserving_contraction
    (amplificationLinearMap (gkslChannel B L t).toLinearMap)
    (fun {_} hY => gksl_exponential_amplification_posSemidef hB L ht hY)
    (gksl_exponential_amplification_trace hB L t) hX

omit [DecidableEq n] in
/-- Positivity of the unamplified saved GKSL channel follows by a one-
dimensional ancilla from its actual complete-positivity theorem. -/
theorem gksl_posSemidef {k : Type*} [Fintype k]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (gkslChannel B L t X).PosSemidef := by
  let Y : Matrix (n × Unit) (n × Unit) ℂ := X.submatrix Prod.fst Prod.fst
  have hY : Y.PosSemidef := hX.submatrix Prod.fst
  have hP := gksl_exponential_amplification_posSemidef hB L ht hY
  have hQ := hP.submatrix (fun i : n => (i, ()))
  have he : (matrixAmplification (gkslChannel B L t) Y).submatrix
      (fun i : n => (i, ())) (fun i : n => (i, ())) = gkslChannel B L t X := by
    ext i j
    change (gkslChannel B L t (fun a b => Y (a, ()) (b, ()))) i j = _
    have hYX : (fun a b => Y (a, ()) (b, ())) = X := by ext a b; rfl
    rw [hYX]
  exact he ▸ hQ

/-- Genuine unamplified finite-matrix Schatten 1 contraction of the actual
bounded-operator GKSL exponential, on Hermitian inputs. -/
theorem gksl_contraction [Nonempty n] {k : Type*} [Fintype k]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    norm (gkslChannel B L t X) ≤ norm X :=
  positive_trace_preserving_contraction (gkslChannel B L t).toLinearMap
    (fun {_} hY => gksl_posSemidef hB L ht hY)
    (gksl_exponential_trace_preserving hB L t) hX

end C113.SchattenOne
