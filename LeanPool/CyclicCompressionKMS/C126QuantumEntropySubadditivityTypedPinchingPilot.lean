/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126TypedPinchingJoinSpectralPilot
public import LeanPool.CyclicCompressionKMS.C126SubaddDirectPSDHelperPilot
public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyConcavityDraft
public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyFlaggedBlockDraft

/-! Private full theorem retry using the separately compiled, explicitly
DecidableEq-parametric pinching helper. All remaining mathematical proof bodies
are preserved from the earlier direct-probability full draft. The only endpoint
claim here is finite noncommuting density subadditivity and its conditional
upper-bound/mutual-information corollaries. -/

@[expose] public section

noncomputable section
namespace C126QuantumEntropy.SubadditivityDraft
open Matrix C126TypedCyclicDraft
open scoped BigOperators Kronecker ComplexOrder MatrixOrder ComplexConjugate
attribute [local instance] Classical.propDecidable

variable {A B : Type} [Fintype A] [Fintype B]



section Classical
variable (p : A → B → ℝ)
/-- The mass of a row of the classical joint distribution. -/
def rowMass (a : A) : ℝ := ∑ b, p a b
/-- The mass of a column of the classical joint distribution. -/
def columnMass (b : B) : ℝ := ∑ a, p a b

/-- The positive-cell log-ratio bound, with an explicit zero-cell branch.
For p=0 it is merely 0 <= r*c; log(0) is never divided by or expanded. -/
lemma cell_log_ratio_le (p r c : ℝ) (hp : 0 ≤ p) (hpr : p ≤ r) (hpc : p ≤ c) :
    Real.negMulLog p + p * Real.log r + p * Real.log c ≤ r*c-p := by
  by_cases hp0 : p = 0
  · subst p
    simpa using mul_nonneg hpr hpc
  have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hr : 0 < r := lt_of_lt_of_le hpp hpr
  have hc : 0 < c := lt_of_lt_of_le hpp hpc
  have hq : 0 < r*c := mul_pos hr hc
  have hl := Real.log_le_sub_one_of_pos (div_pos hq hpp)
  have hm := mul_le_mul_of_nonneg_left hl hp
  have hcancel : p * (r*c/p-1) = r*c-p := by
    field_simp [hp0]
  rw [hcancel, Real.log_div (ne_of_gt hq) hp0,
    Real.log_mul (ne_of_gt hr) (ne_of_gt hc)] at hm
  dsimp [Real.negMulLog]
  nlinarith [hm]

/-- Finite joint Shannon subadditivity from log(x)<=x-1, with no positive
support, nonempty index, desired entropy, or independence premise. -/
theorem classical_joint_subadditivity
    (hp : ∀ a b, 0 ≤ p a b) (ht : (∑ a, ∑ b, p a b) = 1) :
    (∑ a, ∑ b, Real.negMulLog (p a b)) ≤
      (∑ a, Real.negMulLog (rowMass p a)) +
      (∑ b, Real.negMulLog (columnMass p b)) := by
  classical
  have hr0 (a : A) : 0 ≤ rowMass p a := Finset.sum_nonneg fun b _ => hp a b
  have hc0 (b : B) : 0 ≤ columnMass p b := Finset.sum_nonneg fun a _ => hp a b
  have hr1 : (∑ a, rowMass p a) = 1 := ht
  have hc1 : (∑ b, columnMass p b) = 1 := by
    unfold columnMass
    rw [Finset.sum_comm]
    exact ht
  have hpr (a : A) (b : B) : p a b ≤ rowMass p a :=
    Finset.single_le_sum (fun k _ => hp a k) (Finset.mem_univ b)
  have hpc (a : A) (b : B) : p a b ≤ columnMass p b :=
    Finset.single_le_sum (fun k _ => hp k b) (Finset.mem_univ a)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      cell_log_ratio_le (p a b) (rowMass p a) (columnMass p b)
        (hp a b) (hpr a b) (hpc a b)
  have hq : (∑ a, ∑ b, rowMass p a * columnMass p b) = 1 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hr1, hc1, one_mul]
  have hlr : (∑ a, ∑ b, p a b * Real.log (rowMass p a)) =
      -(∑ a, Real.negMulLog (rowMass p a)) := by
    calc
      _ = ∑ a, rowMass p a * Real.log (rowMass p a) := by
        apply Finset.sum_congr rfl
        intro a _
        exact (Finset.sum_mul _ _ _).symm
      _ = _ := by simp [Real.negMulLog, Finset.sum_neg_distrib]
  have hlc : (∑ a, ∑ b, p a b * Real.log (columnMass p b)) =
      -(∑ b, Real.negMulLog (columnMass p b)) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ b, columnMass p b * Real.log (columnMass p b) := by
        apply Finset.sum_congr rfl
        intro b _
        exact (Finset.sum_mul _ _ _).symm
      _ = _ := by simp [Real.negMulLog, Finset.sum_neg_distrib]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  rw [hq, ht, hlr, hlc] at hs
  linarith
end Classical

section ActualMarginals

/-- Target A is first; the basis is the tensor of the two ACTUAL chosen local
unitaries. It is not a basis simultaneously diagonalizing the joint state. -/
def productBasis (X : Matrix (A × B) (A × B) ℂ)
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix (A × B) (A × B) ℂ)
    (star (productUnitary U V)) X

/-- A three-sum permutation is exposed to make the partial-trace contraction
below independent of an assumed covariance certificate. -/
lemma sum_three_rotate {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℂ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma sum_three_reverse {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℂ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  rw [sum_three_rotate]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_comm

/-- This is the row orthogonality needed when the traced-out output index
is summed. It follows from VV*=I, rather than a supplied overlap premise. -/
lemma unitary_rows_contract {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (i j : I) :
    (∑ k, conj ((U : Matrix I I ℂ) i k) * (U : Matrix I I ℂ) j k) =
      if j = i then 1 else 0 := by
  have h := congrArg (fun Z : Matrix I I ℂ => Z j i) (Unitary.coe_mul_star_self U)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply, mul_comm] using h

/-- Literal product-basis entry. Both matrix multiplications are expanded;
all coefficients refer to actual U,V entries and the actual X. -/
lemma productBasis_entry (X : Matrix (A × B) (A × B) ℂ)
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (a c : A) (b d : B) :
    productBasis X U V (a,b) (c,d) =
      ∑ x : A × B, ∑ y : A × B,
        (conj ((U : Matrix A A ℂ) x.1 a) * conj ((V : Matrix B B ℂ) x.2 b)) *
          X x y * ((U : Matrix A A ℂ) y.1 c * (V : Matrix B B ℂ) y.2 d) := by
  simp only [productBasis, Unitary.conjStarAlgAut_star_apply,
    Matrix.mul_apply, Finset.sum_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [productUnitary]

/-- The A marginal in the true local basis. All B coefficients contract by
VV*=I; no joint-diagonality, covariance, or desired row-mass certificate. -/
lemma productBasis_rightTrace (X : Matrix (A × B) (A × B) ℂ)
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ) (a c : A) :
    (∑ b, productBasis X U V (a,b) (c,b)) =
      Unitary.conjStarAlgAut ℂ _ (star U) (Matrix.of (rightTrace X)) a c := by
  calc
    _ = ∑ x : A × B, ∑ y : A × B, ∑ b,
        (conj ((U : Matrix A A ℂ) x.1 a) * conj ((V : Matrix B B ℂ) x.2 b)) *
          X x y * ((U : Matrix A A ℂ) y.1 c * (V : Matrix B B ℂ) y.2 b) := by
      simp_rw [productBasis_entry]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ x : A × B, ∑ y : A × B,
        (conj ((U : Matrix A A ℂ) x.1 a) * X x y * (U : Matrix A A ℂ) y.1 c) *
          (if y.2 = x.2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = (conj ((U : Matrix A A ℂ) x.1 a) * X x y * (U : Matrix A A ℂ) y.1 c) *
            (∑ b, conj ((V : Matrix B B ℂ) x.2 b) * (V : Matrix B B ℂ) y.2 b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
        _ = _ := by rw [unitary_rows_contract]
    _ = ∑ x : A × B, ∑ y : A,
        conj ((U : Matrix A A ℂ) x.1 a) * X x (y,x.2) * (U : Matrix A A ℂ) y c := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Fintype.sum_prod_type]
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_three_rotate]
      simp only [Unitary.conjStarAlgAut_star_apply, Matrix.mul_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.of_apply, rightTrace, Finset.sum_mul, Finset.mul_sum, Complex.star_def]

/-- The B marginal in the true local basis, independently contracting A.
Its orientation agrees with leftTrace, which discards the FIRST factor A. -/
lemma productBasis_leftTrace (X : Matrix (A × B) (A × B) ℂ)
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ) (b d : B) :
    (∑ a, productBasis X U V (a,b) (a,d)) =
      Unitary.conjStarAlgAut ℂ _ (star V) (Matrix.of (leftTrace X)) b d := by
  calc
    _ = ∑ x : A × B, ∑ y : A × B, ∑ a,
        (conj ((U : Matrix A A ℂ) x.1 a) * conj ((V : Matrix B B ℂ) x.2 b)) *
          X x y * ((U : Matrix A A ℂ) y.1 a * (V : Matrix B B ℂ) y.2 d) := by
      simp_rw [productBasis_entry]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ x : A × B, ∑ y : A × B,
        (conj ((V : Matrix B B ℂ) x.2 b) * X x y * (V : Matrix B B ℂ) y.2 d) *
          (if y.1 = x.1 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = (conj ((V : Matrix B B ℂ) x.2 b) * X x y * (V : Matrix B B ℂ) y.2 d) *
            (∑ a, conj ((U : Matrix A A ℂ) x.1 a) * (U : Matrix A A ℂ) y.1 a) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = _ := by rw [unitary_rows_contract]
    _ = ∑ x : A × B, ∑ y : B,
        conj ((V : Matrix B B ℂ) x.2 b) * X x (x.1,y) * (V : Matrix B B ℂ) y d := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Fintype.sum_prod_type]
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_three_reverse]
      simp only [Unitary.conjStarAlgAut_star_apply, Matrix.mul_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.of_apply, leftTrace, Finset.sum_mul, Finset.mul_sum, Complex.star_def]

omit [Fintype A] in
/-- Positivity of the A marginal follows from the sum of actual principal
submatrices, matching the accepted analogous B-marginal proof. -/
lemma rightTrace_posSemidef (X : Matrix (A × B) (A × B) ℂ) (hX : X.PosSemidef) :
    (Matrix.of (rightTrace X)).PosSemidef := by
  have he : Matrix.of (rightTrace X) =
      ∑ b, X.submatrix (fun a => (a,b)) (fun a => (a,b)) := by
    ext a c
    simp [rightTrace, Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun b _ => hX.submatrix (fun a => (a,b))

lemma trace_rightTrace (X : Matrix (A × B) (A × B) ℂ) :
    Matrix.trace (Matrix.of (rightTrace X)) = Matrix.trace X := by
  simp [Matrix.trace, rightTrace, Fintype.sum_prod_type]

/-- Both dimensions are positive for an actual bipartite trace-one state.
No Nonempty assumption is silently added to the entropy endpoints. -/
lemma density_marginal_dimensions_pos (X : Matrix (A × B) (A × B) ℂ)
    (htX : Matrix.trace X = 1) : 0 < Fintype.card A ∧ 0 < Fintype.card B := by
  exact ⟨card_pos_of_trace_one (Matrix.of (rightTrace X)) ((trace_rightTrace X).trans htX),
    card_pos_of_trace_one (Matrix.of (leftTrace X))
      ((FlaggedBlockDraft.trace_leftTrace X).trans htX)⟩

/-- The row masses in the product basis are the actual A marginal eigenvalues. -/
lemma rowMass_productBasis_eigenvalues
    (X : Matrix (A × B) (A × B) ℂ)
    (hA : (Matrix.of (rightTrace X)).PosSemidef)
    (V : Matrix.unitaryGroup B ℂ) (a : A) :
    rowMass (fun a b =>
      (productBasis X hA.isHermitian.eigenvectorUnitary V (a,b) (a,b)).re) a =
      hA.isHermitian.eigenvalues a := by
  let U := hA.isHermitian.eigenvectorUnitary
  calc
    rowMass (fun a b => (productBasis X U V (a,b) (a,b)).re) a =
        (Unitary.conjStarAlgAut ℂ _ (star U)
          (Matrix.of (rightTrace X)) a a).re := by
      change (∑ b, (productBasis X U V (a,b) (a,b)).re) = _
      simpa only [Complex.re_sum] using
        congrArg Complex.re (productBasis_rightTrace X U V a a)
    _ = hA.isHermitian.eigenvalues a := by
      change (Unitary.conjStarAlgAut ℂ _
        (star hA.isHermitian.eigenvectorUnitary)
        (Matrix.of (rightTrace X)) a a).re = _
      rw [hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary]
      simp

/-- The column masses in the product basis are the actual B marginal eigenvalues. -/
lemma columnMass_productBasis_eigenvalues
    (X : Matrix (A × B) (A × B) ℂ)
    (hB : (Matrix.of (leftTrace X)).PosSemidef)
    (U : Matrix.unitaryGroup A ℂ) (b : B) :
    columnMass (fun a b =>
      (productBasis X U hB.isHermitian.eigenvectorUnitary (a,b) (a,b)).re) b =
      hB.isHermitian.eigenvalues b := by
  let V := hB.isHermitian.eigenvectorUnitary
  calc
    columnMass (fun a b => (productBasis X U V (a,b) (a,b)).re) b =
        (Unitary.conjStarAlgAut ℂ _ (star V)
          (Matrix.of (leftTrace X)) b b).re := by
      change (∑ a, (productBasis X U V (a,b) (a,b)).re) = _
      simpa only [Complex.re_sum] using
        congrArg Complex.re (productBasis_leftTrace X U V b b)
    _ = hB.isHermitian.eigenvalues b := by
      change (Unitary.conjStarAlgAut ℂ _
        (star hB.isHermitian.eigenvectorUnitary)
        (Matrix.of (leftTrace X)) b b).re = _
      rw [hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary]
      simp

/-- Pure finite-sum join; the public theorem below derives every premise from X. -/
private theorem entropy_subadditive_of_actual_masses
    (X : Matrix (A × B) (A × B) ℂ)
    (hA : (Matrix.of (rightTrace X)).PosSemidef)
    (hB : (Matrix.of (leftTrace X)).PosSemidef)
    (p : A → B → ℝ)
    (hp : ∀ a b, 0 ≤ p a b)
    (htp : (∑ a, ∑ b, p a b) = 1)
    (hr : ∀ a, rowMass p a = hA.isHermitian.eigenvalues a)
    (hc : ∀ b, columnMass p b = hB.isHermitian.eigenvalues b)
    (hpinch : entropy X ≤ ∑ a, ∑ b, Real.negMulLog (p a b)) :
    entropy X ≤ entropy (Matrix.of (rightTrace X)) +
      entropy (Matrix.of (leftTrace X)) := by
  have hclassical := classical_joint_subadditivity p hp htp
  have hra : (∑ a, Real.negMulLog (rowMass p a)) =
      entropy (Matrix.of (rightTrace X)) := by
    simp_rw [hr]
    exact (entropy_eq_spectral_sum _ hA.isHermitian).symm
  have hcb : (∑ b, Real.negMulLog (columnMass p b)) =
      entropy (Matrix.of (leftTrace X)) := by
    simp_rw [hc]
    exact (entropy_eq_spectral_sum _ hB.isHermitian).symm
  calc
    entropy X ≤ ∑ a, ∑ b, Real.negMulLog (p a b) := hpinch
    _ ≤ (∑ a, Real.negMulLog (rowMass p a)) +
        (∑ b, Real.negMulLog (columnMass p b)) := hclassical
    _ = _ := by rw [hra, hcb]

/-- Genuine finite noncommuting quantum subadditivity, for the SAME actual
trace-CFC entropy. Marginal spectra/bases are constructed internally; no
pinching, classical entropy, row-mass, diagonalization, or desired quantum
inequality appears as an endpoint premise. -/
theorem entropy_subadditive_density (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    entropy X ≤ entropy (Matrix.of (rightTrace X)) + entropy (Matrix.of (leftTrace X)) := by
  let XA := Matrix.of (rightTrace X)
  let XB := Matrix.of (leftTrace X)
  have hA : XA.PosSemidef := rightTrace_posSemidef X hX
  have hB : XB.PosSemidef := FlaggedBlockDraft.leftTrace_posSemidef X hX
  let U := hA.isHermitian.eigenvectorUnitary
  let V := hB.isHermitian.eigenvectorUnitary
  /- Define the probability cell by the literal conjugated diagonal. Its
     positivity target is syntactically the generic unitary theorem, so Lean
     need not normalize `productBasis` while checking this proof. -/
  let p : A → B → ℝ := productDiagonalProbability X U V
  have hp (a : A) (b : B) : 0 ≤ p a b := by
    change 0 ≤ (Unitary.conjStarAlgAut ℂ (Matrix (A × B) (A × B) ℂ)
      (star (productUnitary U V)) X (a,b) (a,b)).re
    exact SubadditivityDirectDiagonalPilot.direct_product_diagonal_nonneg X hX U V a b
  /- The old product-basis name is needed only by the proven partial-trace
     identities. This equality unfolds one small definition once; no
     positivity proof rewrites through it. -/
  have hpe : p = (fun a b => (productBasis X U V (a,b) (a,b)).re) := by
    funext a b
    rfl
  have hr (a : A) : rowMass p a = hA.isHermitian.eigenvalues a := by
    rw [hpe]
    exact rowMass_productBasis_eigenvalues X hA V a
  have hc (b : B) : columnMass p b = hB.isHermitian.eigenvalues b := by
    rw [hpe]
    exact columnMass_productBasis_eigenvalues X hB U b
  have htp : (∑ a, ∑ b, p a b) = 1 := by
    change (∑ a, rowMass p a) = 1
    simp_rw [hr]
    rw [sum_eigenvalues_eq_real_trace XA hA.isHermitian]
    change (Matrix.trace (Matrix.of (rightTrace X))).re = 1
    rw [trace_rightTrace, htX]
    simp
  have hpinch : entropy X ≤ ∑ a, ∑ b, Real.negMulLog (p a b) :=
    entropy_le_product_probability X hX U V
  exact entropy_subadditive_of_actual_masses X hA hB p hp htp hr hc hpinch

/-- Only the UPPER conditional bound. Target A is first and B is the entire
conditioning system, exactly as in the accepted conditionalEntropy definition. -/
theorem conditionalEntropy_le_target_entropy (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    conditionalEntropy X ≤ entropy (Matrix.of (rightTrace X)) := by
  have h := entropy_subadditive_density X hX htX
  unfold conditionalEntropy
  linarith

/-- Historical development note before the 2026-11-26 pinned build.
The target-only one-sided dimension bound. The single-system bound is
the staged uncompiled range dependency, so this draft gets no kernel credit. -/
theorem conditionalEntropy_le_log_target_card (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    conditionalEntropy X ≤ Real.log (Fintype.card A) := by
  exact (conditionalEntropy_le_target_entropy X hX htX).trans
    (entropy_density_le_log_card (Matrix.of (rightTrace X))
      (rightTrace_posSemidef X hX) ((trace_rightTrace X).trans htX))

theorem conditionalEntropy_upper_chain (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) :
    conditionalEntropy X ≤ entropy (Matrix.of (rightTrace X)) ∧
      entropy (Matrix.of (rightTrace X)) ≤ Real.log (Fintype.card A) :=
  ⟨conditionalEntropy_le_target_entropy X hX htX,
    entropy_density_le_log_card (Matrix.of (rightTrace X))
      (rightTrace_posSemidef X hX) ((trace_rightTrace X).trans htX)⟩

/-- Direct permissible subadditivity corollary; no quantitative information
continuity or information limit is asserted. -/
theorem mutualInformation_nonneg_density (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (htX : Matrix.trace X = 1) : 0 ≤ mutualInformation X := by
  have h := entropy_subadditive_density X hX htX
  unfold mutualInformation
  linarith
end ActualMarginals
end C126QuantumEntropy.SubadditivityDraft
