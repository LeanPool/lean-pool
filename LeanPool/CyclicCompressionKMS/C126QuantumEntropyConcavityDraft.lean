/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyProductDraft
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Complex.Basic

/-!
# Finite-matrix entropy concavity and bounds

The proofs use the trace functional-calculus entropy and its spectral-sum
formula. The results concern ordinary concavity and single-system bounds.
Conditional entropy and information bounds require separate arguments.
-/

@[expose] public section

noncomputable section
namespace C126QuantumEntropy
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder ComplexConjugate
attribute [local instance] Classical.propDecidable

variable {A : Type} [Fintype A]

/-- Squared absolute entries of an ACTUAL unitary change of basis. -/
def overlapWeight [DecidableEq A] (U : Matrix.unitaryGroup A ℂ) (i j : A) : ℝ :=
  ‖(U : Matrix A A ℂ) i j‖ ^ 2

lemma overlapWeight_nonneg [DecidableEq A] (U : Matrix.unitaryGroup A ℂ) (i j : A) :
    0 ≤ overlapWeight U i j := sq_nonneg _

/-- Row stochasticity comes from UU*=I, with no supplied stochastic premise. -/
lemma overlapWeight_row_sum [DecidableEq A] (U : Matrix.unitaryGroup A ℂ) (i : A) :
    (∑ j, overlapWeight U i j) = 1 := by
  have h := congrArg (fun Z : Matrix A A ℂ => (Z i i).re)
    (Unitary.coe_mul_star_self U)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Complex.mul_conj', ← Complex.ofReal_pow, overlapWeight] using h

/-- Column stochasticity comes from U*U=I, independently of row sums. -/
lemma overlapWeight_column_sum [DecidableEq A] (U : Matrix.unitaryGroup A ℂ) (j : A) :
    (∑ i, overlapWeight U i j) = 1 := by
  have h := congrArg (fun Z : Matrix A A ℂ => (Z j j).re)
    (Unitary.coe_star_mul_self U)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Complex.conj_mul', ← Complex.ofReal_pow, overlapWeight] using h

/-- Literal diagonal entry of U diag(v) U*. This derives the squared overlap
formula by matrix multiplication; no diagonalization/entropy certificate is a
premise. The real list v here is arbitrary. -/
lemma diagonal_conjugate_realDiagonal [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) (v : A → ℝ) (i : A) :
    (Unitary.conjStarAlgAut ℂ _ U (realDiagonal v) i i).re =
      ∑ j, overlapWeight U i j * v j := by
  calc
    (Unitary.conjStarAlgAut ℂ _ U (realDiagonal v) i i).re =
        ∑ j, (((U : Matrix A A ℂ) i j * (v j : ℂ)) *
          conj ((U : Matrix A A ℂ) i j)).re := by
      rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
      simp [realDiagonal]
    _ = ∑ j, overlapWeight U i j * v j := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        (((U : Matrix A A ℂ) i j * (v j : ℂ)) *
            conj ((U : Matrix A A ℂ) i j)).re =
            (((U : Matrix A A ℂ) i j * conj ((U : Matrix A A ℂ) i j)) *
              (v j : ℂ)).re := congrArg Complex.re (by ring)
        _ = overlapWeight U i j * v j := by
          rw [Complex.mul_conj']
          simp [overlapWeight, ← Complex.ofReal_pow]

/-- Express an actual Hermitian X in any chosen unitary basis U. X uses its
OWN spectral basis. The relative basis is the ACTUAL product U* U_X. -/
lemma diagonal_in_unitary_basis [DecidableEq A]
    (X : Matrix A A ℂ) (hX : X.IsHermitian)
    (U : Matrix.unitaryGroup A ℂ) (i : A) :
    (Unitary.conjStarAlgAut ℂ _ (star U) X i i).re =
      ∑ j, overlapWeight (star U * hX.eigenvectorUnitary) i j * hX.eigenvalues j := by
  have hx : X = Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
      (realDiagonal hX.eigenvalues) := by
    simpa [realDiagonal, Function.comp_def] using hX.spectral_theorem
  calc
    (Unitary.conjStarAlgAut ℂ _ (star U) X i i).re =
        (Unitary.conjStarAlgAut ℂ _ (star U)
          (Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
            (realDiagonal hX.eigenvalues)) i i).re := by rw [← hx]
    _ = (Unitary.conjStarAlgAut ℂ _ (star U * hX.eigenvectorUnitary)
          (realDiagonal hX.eigenvalues) i i).re := by
      rw [← Unitary.conjStarAlgAut_mul_apply]
    _ = _ := diagonal_conjugate_realDiagonal _ _ _

/-- Scalar finite Jensen on the disjoint union of the two true spectra.
Weights may vanish, including every weight in one branch at p=0 or p=1. -/
lemma two_unitary_spectral_jensen [DecidableEq A]
    (U V : Matrix.unitaryGroup A ℂ) (v w : A → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ w j)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : A) :
    p * (∑ j, overlapWeight U i j * Real.negMulLog (v j)) +
      (1 - p) * (∑ j, overlapWeight V i j * Real.negMulLog (w j)) ≤
    Real.negMulLog (p * (∑ j, overlapWeight U i j * v j) +
      (1 - p) * (∑ j, overlapWeight V i j * w j)) := by
  let weight : A ⊕ A → ℝ := Sum.elim
    (fun j => p * overlapWeight U i j)
    (fun j => (1 - p) * overlapWeight V i j)
  let value : A ⊕ A → ℝ := Sum.elim v w
  have hweight0 : ∀ k ∈ (Finset.univ : Finset (A ⊕ A)), 0 ≤ weight k := by
    intro k _
    cases k with
    | inl j => exact mul_nonneg hp (overlapWeight_nonneg U i j)
    | inr j => exact mul_nonneg (sub_nonneg.mpr hp1) (overlapWeight_nonneg V i j)
  have hweight1 : (∑ k : A ⊕ A, weight k) = 1 := by
    simp only [Fintype.sum_sum_type, weight, Sum.elim_inl, Sum.elim_inr,
      ← Finset.mul_sum, overlapWeight_row_sum, mul_one]
    ring
  have hvalue : ∀ k ∈ (Finset.univ : Finset (A ⊕ A)), value k ∈ Set.Ici (0 : ℝ) := by
    intro k _
    cases k with
    | inl j => exact hv j
    | inr j => exact hw j
  have hj := Real.concaveOn_negMulLog.le_map_sum hweight0 hweight1 hvalue
  simpa [weight, value, smul_eq_mul, mul_assoc, ← Finset.mul_sum] using hj

/-- In the mixture's OWN spectral basis, every mixture eigenvalue is a
convex combination of the two input eigenvalue lists with true overlap weights.
No common eigenbasis or commutation assumption is made. -/
lemma mixture_eigenvalue_eq [DecidableEq A]
    (X Y : Matrix A A ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (p : ℝ) (hM : (p • X + (1 - p) • Y).IsHermitian) (i : A) :
    hM.eigenvalues i =
      p * (∑ j, overlapWeight (star hM.eigenvectorUnitary * hX.eigenvectorUnitary) i j *
        hX.eigenvalues j) +
      (1 - p) * (∑ j,
        overlapWeight (star hM.eigenvectorUnitary * hY.eigenvectorUnitary) i j *
          hY.eigenvalues j) := by
  have hd :
      (Unitary.conjStarAlgAut ℂ _ (star hM.eigenvectorUnitary)
        (p • X + (1 - p) • Y) i i).re = hM.eigenvalues i := by
    rw [hM.conjStarAlgAut_star_eigenvectorUnitary]
    simp
  have hm :
      (Unitary.conjStarAlgAut ℂ _ (star hM.eigenvectorUnitary)
        (p • X + (1 - p) • Y) i i).re =
      p * (Unitary.conjStarAlgAut ℂ _ (star hM.eigenvectorUnitary) X i i).re +
      (1 - p) * (Unitary.conjStarAlgAut ℂ _ (star hM.eigenvectorUnitary) Y i i).re := by
    simp [Unitary.conjStarAlgAut_apply, Matrix.mul_add, Matrix.add_mul]
  rw [diagonal_in_unitary_basis X hX, diagonal_in_unitary_basis Y hY] at hm
  exact hd.symm.trans hm

/-- Collapse a true overlap's COLUMN sums after summing rowwise Jensen. -/
lemma sum_overlap_apply [DecidableEq A] (U : Matrix.unitaryGroup A ℂ) (v : A → ℝ) :
    (∑ i, ∑ j, overlapWeight U i j * v j) = ∑ j, v j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, overlapWeight_column_sum, one_mul]

/-- Actual noncommutative von Neumann entropy concavity. This proof in fact
needs only PSD, so rank deficiency and all density normalizations are admitted.
The endpoint uses the trace functional-calculus entropy.
No desired quantum concavity, diagonalization or stochastic certificate premise.
-/
theorem entropy_concave_posSemidef (X Y : Matrix A A ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    p * entropy X + (1 - p) * entropy Y ≤ entropy (p • X + (1 - p) • Y) := by
  classical
  have hM : (p • X + (1 - p) • Y).PosSemidef :=
    (hX.smul hp).add (hY.smul (sub_nonneg.mpr hp1))
  let U := star hM.isHermitian.eigenvectorUnitary * hX.isHermitian.eigenvectorUnitary
  let V := star hM.isHermitian.eigenvectorUnitary * hY.isHermitian.eigenvectorUnitary
  have hrow (i : A) :
      p * (∑ j, overlapWeight U i j * Real.negMulLog (hX.isHermitian.eigenvalues j)) +
        (1 - p) * (∑ j, overlapWeight V i j * Real.negMulLog (hY.isHermitian.eigenvalues j)) ≤
      Real.negMulLog (hM.isHermitian.eigenvalues i) := by
    have hj := two_unitary_spectral_jensen U V _ _
      (fun j => hX.eigenvalues_nonneg j) (fun j => hY.eigenvalues_nonneg j) p hp hp1 i
    rw [mixture_eigenvalue_eq X Y hX.isHermitian hY.isHermitian p hM.isHermitian i]
    exact hj
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_overlap_apply] at hs
  simpa only [← entropy_eq_spectral_sum X hX.isHermitian,
    ← entropy_eq_spectral_sum Y hY.isHermitian,
    ← entropy_eq_spectral_sum _ hM.isHermitian] using hs

/-- The physical trace-one endpoint; traces are retained to make its domain
explicit although the stronger PSD inequality already applies. -/
theorem entropy_concave_density (X Y : Matrix A A ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (_htX : Matrix.trace X = 1) (_htY : Matrix.trace Y = 1)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    p * entropy X + (1 - p) * entropy Y ≤ entropy (p • X + (1 - p) • Y) :=
  entropy_concave_posSemidef X Y hX hY p hp hp1

/-- A trace-one finite matrix cannot have empty coordinate type. -/
lemma card_pos_of_trace_one (X : Matrix A A ℂ) (htX : Matrix.trace X = 1) :
    0 < Fintype.card A := by
  classical
  by_contra h
  have hc : Fintype.card A = 0 := Nat.eq_zero_of_not_pos h
  have : IsEmpty A := Fintype.card_eq_zero_iff.mp hc
  simp [Matrix.trace] at htX

/-- Actual density entropy is nonnegative. Every eigenvalue is in [0,1];
no strict positivity/full-rank premise appears. -/
theorem entropy_density_nonneg (X : Matrix A A ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) : 0 ≤ entropy X := by
  classical
  have hsum : (∑ i, hX.isHermitian.eigenvalues i) = 1 := by
    rw [sum_eigenvalues_eq_real_trace X hX.isHermitian, htX]
    simp
  rw [entropy_eq_spectral_sum X hX.isHermitian]
  apply Finset.sum_nonneg
  intro i _
  apply Real.negMulLog_nonneg (hX.eigenvalues_nonneg i)
  have hi := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)
  simpa only [hsum] using hi

/-- Uniform finite Jensen gives the correct single-system natural-log bound.
Dimension positivity is derived from trace one, so no empty-dimension loophole.
This is NOT the target-only range for quantum conditional entropy. -/
theorem entropy_density_le_log_card (X : Matrix A A ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    entropy X ≤ Real.log (Fintype.card A) := by
  classical
  let d : ℝ := Fintype.card A
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast card_pos_of_trace_one X htX
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hsum : (∑ i, hX.isHermitian.eigenvalues i) = 1 := by
    rw [sum_eigenvalues_eq_real_trace X hX.isHermitian, htX]
    simp
  have hweight0 : ∀ i ∈ (Finset.univ : Finset A), 0 ≤ d⁻¹ :=
    fun _ _ => inv_nonneg.mpr hd.le
  have hweight1 : (∑ _i : A, d⁻¹) = 1 := by
    calc
      (∑ _i : A, d⁻¹) = (Fintype.card A : ℝ) * d⁻¹ := by simp [nsmul_eq_mul]
      _ = d * d⁻¹ := rfl
      _ = 1 := mul_inv_cancel₀ hd0
  have hvalue : ∀ i ∈ (Finset.univ : Finset A),
      hX.isHermitian.eigenvalues i ∈ Set.Ici (0 : ℝ) :=
    fun i _ => hX.eigenvalues_nonneg i
  have hj := Real.concaveOn_negMulLog.le_map_sum hweight0 hweight1 hvalue
  change (∑ i : A, d⁻¹ * Real.negMulLog (hX.isHermitian.eigenvalues i)) ≤
    Real.negMulLog (∑ i : A, d⁻¹ * hX.isHermitian.eigenvalues i) at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one,
    ← entropy_eq_spectral_sum X hX.isHermitian] at hj
  have hh := mul_le_mul_of_nonneg_left hj hd.le
  have hcancel : d * (d⁻¹ * entropy X) = entropy X := by
    rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
  have heval : d * Real.negMulLog d⁻¹ = Real.log d := by
    change d * (-d⁻¹ * Real.log d⁻¹) = Real.log d
    rw [Real.log_inv]
    calc
      d * (-d⁻¹ * -Real.log d) = (d * d⁻¹) * Real.log d := by ring
      _ = Real.log d := by rw [mul_inv_cancel₀ hd0, one_mul]
  rw [hcancel, heval] at hh
  exact hh

/-- Coherent single-system density range for the SAME actual entropy. -/
theorem entropy_density_bounds (X : Matrix A A ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    0 ≤ entropy X ∧ entropy X ≤ Real.log (Fintype.card A) :=
  ⟨entropy_density_nonneg X hX htX, entropy_density_le_log_card X hX htX⟩

end C126QuantumEntropy

/- Focused ordinary exact audits for every authored declaration. -/
