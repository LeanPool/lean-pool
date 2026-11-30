/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.FiniteSpectralCoupling

/-! The binary classical-quantum channel and its tracial helper spectral coupling. -/

@[expose] public section

noncomputable section
open scoped MatrixOrder ComplexOrder Kronecker
open Matrix Unitary

namespace C003B.TracialBinaryCQ
open QuantumEntropy PositiveTrace SpectralBlockTrace
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The two coordinate weights of a binary probability distribution. -/
def binarySpectrum (p : ℝ) (b : Fin 2) : ℝ := if b = 0 then p else 1-p
/-- The diagonal density matrix with the binary spectrum. -/
def binaryState (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := realDiagonal (binarySpectrum p)
/-- The relative entropy between two interior binary distributions. -/
def binaryDivergence (p q : ℝ) : ℝ :=
  p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q))
/-- The diagonal projector onto the input label zero. -/
def zeroProjector : Matrix (Fin 2) (Fin 2) ℂ := realDiagonal fun b => if b = 0 then 1 else 0
/-- The diagonal projector onto the input label one. -/
def oneProjector : Matrix (Fin 2) (Fin 2) ℂ := realDiagonal fun b => if b = 0 then 0 else 1

/-- This is literally diag(A,I-A)/k, in input-label × helper coordinates. -/
def pinchedState (A : Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  (Fintype.card n : ℝ)⁻¹ • (zeroProjector ⊗ₖ A + oneProjector ⊗ₖ (1-A))

/-- Literal output of the binary measure-prepare channel at the pinched state. -/
def cqOutput (τ₀ τ₁ : Matrix m m ℂ) (A : Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  (Fintype.card n : ℝ)⁻¹ • (τ₀ ⊗ₖ A + τ₁ ⊗ₖ (1-A))

/-- The finite output type m represents the common physical support
E = supp(τ₀+τ₁). No ambient faithfulness of either endpoint is required. -/
def OnCommonSupport (τ₀ τ₁ : Matrix m m ℂ) : Prop :=
  τ₀.PosSemidef ∧ τ₁.PosSemidef ∧ Matrix.trace τ₀ = 1 ∧ Matrix.trace τ₁ = 1 ∧
    (τ₀+τ₁).PosDef

/-- The convex mixture of the two output density matrices at weight `p`. -/
def omega (τ₀ τ₁ : Matrix m m ℂ) (p : ℝ) : Matrix m m ℂ := p • τ₀ + (1-p) • τ₁
/-- A matrix whose positive-definite complement and itself define an interior effect. -/
def FaithfulEffect (A : Matrix n n ℂ) : Prop := A.PosDef ∧ (1-A).PosDef

/-- The binary preparation channel applied to the diagonal label blocks. -/
def binaryCQAction (τ₀ τ₁ : Matrix m m ℂ)
    (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  fun x y => R (0,x.2) (0,y.2) * τ₀ x.1 y.1 + R (1,x.2) (1,y.2) * τ₁ x.1 y.1

/-- The helper state obtained by tracing over the binary input label. -/
def helperMarginal (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ b, R (b,i) (b,j)

lemma overlap_eq_column_inner (U V : unitary (Matrix n n ℂ)) (i j : n) :
    overlap U V i j = Complex.normSq (∑ r, star ((U : Matrix n n ℂ) r i) *
      (V : Matrix n n ℂ) r j) := by
  rfl

lemma overlap_probability [Nonempty n] (U V : unitary (Matrix n n ℂ)) :
    (Fintype.card n : ℝ)⁻¹ * ∑ i, ∑ j, overlap U V i j = 1 := by
  simp_rw [overlap_rows]
  simp [Fintype.card_ne_zero]

omit [Fintype n] in
lemma faithfulEffect_isEffect {A : Matrix n n ℂ} (hA : FaithfulEffect A) : IsEffect A :=
  ⟨hA.1.posSemidef.nonneg, hA.2.posSemidef⟩

lemma pinchedState_blocks (A : Matrix n n ℂ) (i j : n) :
    pinchedState A (0,i) (0,j) = ((Fintype.card n : ℝ)⁻¹ : ℂ) * A i j ∧
    pinchedState A (1,i) (1,j) = ((Fintype.card n : ℝ)⁻¹ : ℂ) * (1-A) i j ∧
    pinchedState A (0,i) (1,j) = 0 ∧ pinchedState A (1,i) (0,j) = 0 := by
  simp [pinchedState, zeroProjector, oneProjector, realDiagonal,
    Matrix.kroneckerMap_apply, Complex.real_smul]

omit [Fintype m] [DecidableEq m] in
lemma binaryCQAction_pinched (τ₀ τ₁ : Matrix m m ℂ) (A : Matrix n n ℂ) :
    binaryCQAction τ₀ τ₁ (pinchedState A) = cqOutput τ₀ τ₁ A := by
  ext x y
  simp only [binaryCQAction, (pinchedState_blocks A _ _).1,
    (pinchedState_blocks A _ _).2.1, cqOutput, Matrix.smul_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Complex.real_smul]
  push_cast
  ring

lemma pinchedState_helperMarginal (A : Matrix n n ℂ) :
    helperMarginal (pinchedState A) = (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) := by
  ext i j
  simp only [helperMarginal, Fin.sum_univ_two, (pinchedState_blocks A _ _).1,
    (pinchedState_blocks A _ _).2.1, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
  push_cast
  ring

lemma binaryState_eq (p : ℝ) :
    binaryState p = p • zeroProjector + (1-p) • oneProjector := by
  ext b c
  fin_cases b <;> fin_cases c <;>
    simp [binaryState, binarySpectrum, zeroProjector, oneProjector, realDiagonal,
      Complex.real_smul]

lemma binaryState_faithfulDensity (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    IsFaithfulDensity (binaryState p) := by
  have hpos : ∀ b, 0 < binarySpectrum p b := by
    intro b
    fin_cases b <;> simp [binarySpectrum, hp, sub_pos.mpr hp1]
  have hnorm : ∑ b, binarySpectrum p b = 1 := by
    simp [Fin.sum_univ_two, binarySpectrum]
  refine ⟨?_, ?_⟩
  · apply Matrix.PosDef.diagonal
    intro b
    simpa using hpos b
  · simp [binaryState, realDiagonal, Matrix.trace_diagonal, Fin.sum_univ_two, binarySpectrum]

lemma quantumRelEntropy_binaryState (p q : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) :
    quantumRelEntropy (binaryState p) (binaryState q) = binaryDivergence p q := by
  rw [binaryState, binaryState, quantumRelEntropy_realDiagonal]
  · simp [Fin.sum_univ_two, binarySpectrum, binaryDivergence]
  · intro b
    fin_cases b <;> simp [binarySpectrum, hp, sub_pos.mpr hp1]
  · intro b
    fin_cases b <;> simp [binarySpectrum, hq, sub_pos.mpr hq1]

omit [DecidableEq m] in
lemma omega_faithfulDensity (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁)
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) : IsFaithfulDensity (omega τ₀ τ₁ p) := by
  let s := min p (1-p)
  have hs : 0 < s := lt_min hp (sub_pos.mpr hp1)
  have hrest : ((p-s) • τ₀ + ((1-p)-s) • τ₁).PosSemidef :=
    (hτ.1.smul (sub_nonneg.mpr (min_le_left _ _))).add
      (hτ.2.1.smul (sub_nonneg.mpr (min_le_right _ _)))
  have he : omega τ₀ τ₁ p = s • (τ₀+τ₁) + ((p-s) • τ₀ + ((1-p)-s) • τ₁) := by
    simp only [omega, smul_add, sub_smul]
    abel
  refine ⟨?_, ?_⟩
  · rw [he]
    exact (posDef_real_smul hτ.2.2.2.2 s hs).add_posSemidef hrest
  · simp only [omega, Matrix.trace_add, Matrix.trace_smul, hτ.2.2.1,
      hτ.2.2.2.1, Complex.real_smul, mul_one]
    push_cast
    ring

lemma spectralState_complement (U : unitary (Matrix n n ℂ)) (a : n → ℝ) :
    spectralState U (fun i => 1-a i) = 1-spectralState U a := by
  have hd : realDiagonal (fun i => 1-a i) = 1-realDiagonal a := by
    ext i j
    by_cases h : i = j <;> simp [realDiagonal, h]
  rw [spectralState, hd, map_sub, map_one]
  rfl

omit [Fintype n] [Fintype m] [DecidableEq m] in
lemma blockDiagonal_weighted (T : Matrix m m ℂ) (a : n → ℝ) :
    Matrix.blockDiagonal (fun i => a i • T) = T ⊗ₖ realDiagonal a := by
  ext x y
  simp only [Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply, realDiagonal,
    Matrix.diagonal_apply, Matrix.smul_apply, Complex.real_smul]
  split_ifs <;> simp_all [mul_comm]

lemma blockLift_weighted (U : unitary (Matrix n n ℂ)) (T : Matrix m m ℂ) (a : n → ℝ) :
    blockLift U (fun i => a i • T) = T ⊗ₖ spectralState U a := by
  rw [blockLift, blockDiagonal_weighted, conjStarAlgAut_apply]
  change ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) * (T ⊗ₖ realDiagonal a) *
    (((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ))ᴴ) = T ⊗ₖ spectralState U a
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rfl

lemma blockLift_add (U : unitary (Matrix n n ℂ)) (M N : n → Matrix m m ℂ) :
    blockLift U (fun i => M i + N i) = blockLift U M + blockLift U N := by
  change conjStarAlgAut ℂ _ _ (Matrix.blockDiagonal (M+N)) = _
  rw [Matrix.blockDiagonal_add, map_add]
  rfl

lemma blockLift_omega (U : unitary (Matrix n n ℂ)) (τ₀ τ₁ : Matrix m m ℂ) (a : n → ℝ) :
    blockLift U (fun i => omega τ₀ τ₁ (a i)) =
      τ₀ ⊗ₖ spectralState U a + τ₁ ⊗ₖ (1-spectralState U a) := by
  change blockLift U (fun i => (a i) • τ₀ + (1-a i) • τ₁) = _
  rw [blockLift_add, blockLift_weighted, blockLift_weighted, spectralState_complement]

lemma pinchedState_spectral (U : unitary (Matrix n n ℂ)) (a : n → ℝ) :
    pinchedState (spectralState U a) = normalizedLift U (fun i => binaryState (a i)) := by
  have hb : (fun i => binaryState (a i)) =
      (fun i => omega zeroProjector oneProjector (a i)) := by
    funext i
    exact binaryState_eq _
  rw [hb, normalizedLift, blockLift_omega]
  rfl

lemma cqOutput_spectral (U : unitary (Matrix n n ℂ))
    (τ₀ τ₁ : Matrix m m ℂ) (a : n → ℝ) :
    cqOutput τ₀ τ₁ (spectralState U a) = normalizedLift U (fun i => omega τ₀ τ₁ (a i)) := by
  rw [normalizedLift, blockLift_omega]
  rfl

lemma spectralState_posDef_iff (U : unitary (Matrix n n ℂ)) (a : n → ℝ) :
    (spectralState U a).PosDef ↔ ∀ i, 0 < a i := by
  rw [spectralState, conjStarAlgAut_apply, isUnit_coe.posDef_star_right_conjugate_iff]
  simp [realDiagonal]

lemma faithfulEffect_spectralState (U : unitary (Matrix n n ℂ)) (a : n → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i < 1) : FaithfulEffect (spectralState U a) := by
  refine ⟨spectralState_posDef U a (fun i => (ha i).1), ?_⟩
  rw [← spectralState_complement]
  exact spectralState_posDef U _ (fun i => sub_pos.mpr (ha i).2)

lemma faithfulEffect_spectral {A : Matrix n n ℂ} (hA : FaithfulEffect A) :
    ∃ (U : unitary (Matrix n n ℂ)) (a : n → ℝ), A = spectralState U a ∧
      ∀ i, 0 < a i ∧ a i < 1 := by
  let U := hA.1.isHermitian.eigenvectorUnitary
  let a := hA.1.isHermitian.eigenvalues
  have he : A = spectralState U a := hA.1.isHermitian.spectral_theorem
  refine ⟨U, a, he, ?_⟩
  have hc : (spectralState U (fun i => 1-a i)).PosDef := by
    rw [spectralState_complement, ← he]
    exact hA.2
  have hcomp := (spectralState_posDef_iff U _).mp hc
  intro i
  exact ⟨hA.1.eigenvalues_pos i, by linarith [hcomp i]⟩

/-- The two exact DRE23 identities for actual input/output matrices, with
independent helper eigenbases and arbitrary common-support endpoint states. -/
theorem spectral_coupling_identities [Nonempty n] (τ₀ τ₁ : Matrix m m ℂ)
    (hτ : OnCommonSupport τ₀ τ₁) (U V : unitary (Matrix n n ℂ)) (a b : n → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i < 1) (hb : ∀ j, 0 < b j ∧ b j < 1) :
    quantumRelEntropy (cqOutput τ₀ τ₁ (spectralState U a))
        (cqOutput τ₀ τ₁ (spectralState V b)) =
      (Fintype.card n : ℝ)⁻¹ * ∑ i, ∑ j, overlap U V i j *
        quantumRelEntropy (omega τ₀ τ₁ (a i)) (omega τ₀ τ₁ (b j)) ∧
    quantumRelEntropy (pinchedState (spectralState U a)) (pinchedState (spectralState V b)) =
      (Fintype.card n : ℝ)⁻¹ * ∑ i, ∑ j, overlap U V i j * binaryDivergence (a i) (b j) := by
  constructor
  · rw [cqOutput_spectral, cqOutput_spectral, quantumRelEntropy_normalizedLift U V _ _
      (fun i => (omega_faithfulDensity τ₀ τ₁ hτ (a i) (ha i).1 (ha i).2).1)
      (fun j => (omega_faithfulDensity τ₀ τ₁ hτ (b j) (hb j).1 (hb j).2).1)]
  · rw [pinchedState_spectral, pinchedState_spectral, quantumRelEntropy_normalizedLift U V _ _
      (fun i => (binaryState_faithfulDensity (a i) (ha i).1 (ha i).2).1)
      (fun j => (binaryState_faithfulDensity (b j) (hb j).1 (hb j).2).1)]
    simp_rw [quantumRelEntropy_binaryState _ _ (ha _).1 (ha _).2 (hb _).1 (hb _).2]

/-- Arbitrary faithful effects admit the exact two-identity coupling. There is
no commutativity hypothesis on A and B and no common eigenbasis assumption. -/
theorem faithful_effect_spectral_coupling [Nonempty n] (τ₀ τ₁ : Matrix m m ℂ)
    (hτ : OnCommonSupport τ₀ τ₁) {A B : Matrix n n ℂ}
    (hA : FaithfulEffect A) (hB : FaithfulEffect B) :
    ∃ (U V : unitary (Matrix n n ℂ)) (a b : n → ℝ),
      A = spectralState U a ∧ B = spectralState V b ∧
      (∀ i, 0 < a i ∧ a i < 1) ∧ (∀ j, 0 < b j ∧ b j < 1) ∧
      quantumRelEntropy (cqOutput τ₀ τ₁ A) (cqOutput τ₀ τ₁ B) =
        (Fintype.card n : ℝ)⁻¹ * ∑ i, ∑ j, overlap U V i j *
          quantumRelEntropy (omega τ₀ τ₁ (a i)) (omega τ₀ τ₁ (b j)) ∧
      quantumRelEntropy (pinchedState A) (pinchedState B) =
        (Fintype.card n : ℝ)⁻¹ * ∑ i, ∑ j, overlap U V i j * binaryDivergence (a i) (b j) := by
  obtain ⟨U, a, rfl, ha⟩ := faithfulEffect_spectral hA
  obtain ⟨V, b, rfl, hb⟩ := faithfulEffect_spectral hB
  exact ⟨U, V, a, b, rfl, rfl, ha, hb, spectral_coupling_identities τ₀ τ₁ hτ U V a b ha hb⟩

omit [DecidableEq m] in
theorem faithful_pinched_physical [Nonempty n] (τ₀ τ₁ : Matrix m m ℂ)
    (hτ : OnCommonSupport τ₀ τ₁) {A : Matrix n n ℂ} (hA : FaithfulEffect A) :
    IsFaithfulDensity (pinchedState A) ∧ IsFaithfulDensity (cqOutput τ₀ τ₁ A) ∧
      helperMarginal (pinchedState A) = (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) := by
  classical
  obtain ⟨U, a, rfl, ha⟩ := faithfulEffect_spectral hA
  refine ⟨?_, ?_, pinchedState_helperMarginal _⟩
  · rw [pinchedState_spectral]
    exact normalizedLift_faithfulDensity U _
      (fun i => binaryState_faithfulDensity (a i) (ha i).1 (ha i).2)
  · rw [cqOutput_spectral]
    exact normalizedLift_faithfulDensity U _
      (fun i => omega_faithfulDensity τ₀ τ₁ hτ (a i) (ha i).1 (ha i).2)

theorem scalar_bound_transfer [Nonempty n] (τ₀ τ₁ : Matrix m m ℂ)
    (hτ : OnCommonSupport τ₀ τ₁) (η : ℝ)
    (hη : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      quantumRelEntropy (omega τ₀ τ₁ p) (omega τ₀ τ₁ q) ≤ η * binaryDivergence p q)
    {A B : Matrix n n ℂ} (hA : FaithfulEffect A) (hB : FaithfulEffect B) :
    quantumRelEntropy (cqOutput τ₀ τ₁ A) (cqOutput τ₀ τ₁ B) ≤
      η * quantumRelEntropy (pinchedState A) (pinchedState B) := by
  obtain ⟨U, a, rfl, ha⟩ := faithfulEffect_spectral hA
  obtain ⟨V, b, rfl, hb⟩ := faithfulEffect_spectral hB
  obtain ⟨hout, hin⟩ := spectral_coupling_identities τ₀ τ₁ hτ U V a b ha hb
  rw [hout, hin]
  calc
    _ ≤ (Fintype.card n : ℝ)⁻¹ * ∑ i, ∑ j,
        overlap U V i j * (η * binaryDivergence (a i) (b j)) := by
      apply mul_le_mul_of_nonneg_left _ normalization_pos.le
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (hη (a i) (b j) (ha i).1 (ha i).2 (hb j).1 (hb j).2) (overlap_nonneg U V i j)
    _ = _ := by
      have hf : ∀ i j, overlap U V i j * (η * binaryDivergence (a i) (b j)) =
          η * (overlap U V i j * binaryDivergence (a i) (b j)) := by intros; ring
      simp_rw [hf, ← Finset.mul_sum]
      ring

lemma spectralState_const (U : unitary (Matrix n n ℂ)) (p : ℝ) :
    spectralState U (fun _ => p) = p • (1 : Matrix n n ℂ) := by
  have hd : realDiagonal (fun _ : n => p) = p • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [realDiagonal, h, Complex.real_smul]
  rw [spectralState, hd, conjStarAlgAut_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, show (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 from
      coe_mul_star_self U]

lemma quantumRelEntropy_normalizedLift_const [Nonempty n]
    (U V : unitary (Matrix n n ℂ)) (M N : Matrix m m ℂ) (hM : M.PosDef) (hN : N.PosDef) :
    quantumRelEntropy (normalizedLift U (fun _ => M)) (normalizedLift V (fun _ => N)) =
      quantumRelEntropy M N := by
  rw [quantumRelEntropy_normalizedLift U V _ _ (fun _ => hM) (fun _ => hN)]
  simp only [← Finset.sum_mul, overlap_rows, one_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Every scalar pair is realized by literal tracial product input states,
with exactly the scalar input and output divergences. -/
theorem product_pair_witness [Nonempty n] (τ₀ τ₁ : Matrix m m ℂ)
    (hτ : OnCommonSupport τ₀ τ₁) (p q : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    quantumRelEntropy (pinchedState (p • (1 : Matrix n n ℂ)))
        (pinchedState (q • (1 : Matrix n n ℂ))) = binaryDivergence p q ∧
    quantumRelEntropy (cqOutput τ₀ τ₁ (p • (1 : Matrix n n ℂ)))
        (cqOutput τ₀ τ₁ (q • (1 : Matrix n n ℂ))) =
      quantumRelEntropy (omega τ₀ τ₁ p) (omega τ₀ τ₁ q) := by
  let U : unitary (Matrix n n ℂ) := 1
  rw [← spectralState_const U p, ← spectralState_const U q,
    pinchedState_spectral, pinchedState_spectral, cqOutput_spectral, cqOutput_spectral]
  constructor
  · rw [quantumRelEntropy_normalizedLift_const U U _ _
      (binaryState_faithfulDensity p hp hp1).1 (binaryState_faithfulDensity q hq hq1).1,
      quantumRelEntropy_binaryState p q hp hp1 hq hq1]
  · rw [quantumRelEntropy_normalizedLift_const U U _ _
      (omega_faithfulDensity τ₀ τ₁ hτ p hp hp1).1 (omega_faithfulDensity τ₀ τ₁ hτ q hq hq1).1]

lemma pinchedState_product (p : ℝ) :
    pinchedState (p • (1 : Matrix n n ℂ)) =
      (Fintype.card n : ℝ)⁻¹ • (binaryState p ⊗ₖ (1 : Matrix n n ℂ)) := by
  have he : (1 : Matrix n n ℂ) - p • 1 = (1-p) • (1 : Matrix n n ℂ) := by
    rw [sub_smul, one_smul]
  rw [pinchedState, he, Matrix.kronecker_smul, Matrix.kronecker_smul,
    ← Matrix.smul_kronecker, ← Matrix.smul_kronecker, ← Matrix.add_kronecker, ← binaryState_eq]

omit [Fintype m] [DecidableEq m] in
lemma cqOutput_product (τ₀ τ₁ : Matrix m m ℂ) (p : ℝ) :
    cqOutput τ₀ τ₁ (p • (1 : Matrix n n ℂ)) =
      (Fintype.card n : ℝ)⁻¹ • (omega τ₀ τ₁ p ⊗ₖ (1 : Matrix n n ℂ)) := by
  have he : (1 : Matrix n n ℂ) - p • 1 = (1-p) • (1 : Matrix n n ℂ) := by
    rw [sub_smul, one_smul]
  rw [cqOutput, he, Matrix.kronecker_smul, Matrix.kronecker_smul,
    ← Matrix.smul_kronecker, ← Matrix.smul_kronecker, ← Matrix.add_kronecker]
  rfl

omit [DecidableEq m] in
lemma cqOutput_helperMarginal (τ₀ τ₁ : Matrix m m ℂ)
    (hτ₀ : Matrix.trace τ₀ = 1) (hτ₁ : Matrix.trace τ₁ = 1) (A : Matrix n n ℂ) :
    (fun i j => ∑ a, cqOutput τ₀ τ₁ A (a,i) (a,j)) =
      (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) := by
  let c : ℝ := (Fintype.card n : ℝ)⁻¹
  ext i j
  simp only [cqOutput, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Complex.real_smul]
  change (∑ a, (c : ℂ) * (τ₀ a a * A i j + τ₁ a a * (1-A) i j)) =
    (c : ℂ) * (1 : Matrix n n ℂ) i j
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  change (c : ℂ) * (Matrix.trace τ₀ * A i j + Matrix.trace τ₁ * (1-A) i j) = _
  rw [hτ₀, hτ₁]
  simp only [one_mul, Matrix.sub_apply]
  ring

lemma binaryDivergence_pos (p q : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) (hpq : p ≠ q) : 0 < binaryDivergence p q := by
  have hneq : q/p ≠ 1 := by
    intro h
    apply hpq
    have he := (div_eq_iff hp.ne').mp h
    simpa only [one_mul] using he.symm
  have h₁ := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hq hp) hneq) hp
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq1) (sub_pos.mpr hp1)))
      (sub_pos.mpr hp1).le
  have he₁ : p * (q/p-1) = q-p := by field_simp [hp.ne']
  have he₂ : (1-p) * ((1-q)/(1-p)-1) = p-q := by
    field_simp [(sub_pos.mpr hp1).ne']
    ring
  rw [he₁, Real.log_div hq.ne' hp.ne'] at h₁
  rw [he₂, Real.log_div (sub_pos.mpr hq1).ne' (sub_pos.mpr hp1).ne'] at h₂
  unfold binaryDivergence
  rw [Real.log_div hp.ne' hq.ne',
    Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hq1).ne']
  nlinarith

/-- A positive finite-divergence physical pair realizing every nontrivial
scalar ratio at the same helper dimension, without a supremum assumption. -/
theorem positive_product_ratio_witness [Nonempty n] (τ₀ τ₁ : Matrix m m ℂ)
    (hτ : OnCommonSupport τ₀ τ₁) (p q : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) (hpq : p ≠ q) :
    ∃ R S : Matrix (Fin 2 × n) (Fin 2 × n) ℂ,
      IsFaithfulDensity R ∧ IsFaithfulDensity S ∧
      helperMarginal R = (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) ∧
      helperMarginal S = (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) ∧
      0 < quantumRelEntropy R S ∧
      quantumRelEntropy (binaryCQAction τ₀ τ₁ R) (binaryCQAction τ₀ τ₁ S) /
          quantumRelEntropy R S =
        quantumRelEntropy (omega τ₀ τ₁ p) (omega τ₀ τ₁ q) / binaryDivergence p q := by
  have hFp : FaithfulEffect (p • (1 : Matrix n n ℂ)) := by
    rw [← spectralState_const (1 : unitary (Matrix n n ℂ)) p]
    exact faithfulEffect_spectralState _ _ (fun _ => ⟨hp, hp1⟩)
  have hFq : FaithfulEffect (q • (1 : Matrix n n ℂ)) := by
    rw [← spectralState_const (1 : unitary (Matrix n n ℂ)) q]
    exact faithfulEffect_spectralState _ _ (fun _ => ⟨hq, hq1⟩)
  have hP := faithful_pinched_physical τ₀ τ₁ hτ hFp
  have hQ := faithful_pinched_physical τ₀ τ₁ hτ hFq
  have hD := product_pair_witness (n := n) τ₀ τ₁ hτ p q hp hp1 hq hq1
  refine ⟨pinchedState (p • 1), pinchedState (q • 1), hP.1, hQ.1, hP.2.2, hQ.2.2, ?_, ?_⟩
  · rw [hD.1]
    exact binaryDivergence_pos p q hp hp1 hq hq1 hpq
  · rw [binaryCQAction_pinched, binaryCQAction_pinched, hD.1, hD.2]

/-- The operation retaining the two diagonal binary-label blocks. -/
def binaryPinch (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    Matrix (Fin 2 × n) (Fin 2 × n) ℂ := fun x y => if x.1 = y.1 then R x y else 0

omit [Fintype n] [DecidableEq n] in
lemma helperMarginal_binaryPinch (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    helperMarginal (binaryPinch R) = helperMarginal R := by
  ext i j
  simp [helperMarginal, binaryPinch]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma binaryCQAction_binaryPinch (τ₀ τ₁ : Matrix m m ℂ)
    (R : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    binaryCQAction τ₀ τ₁ (binaryPinch R) = binaryCQAction τ₀ τ₁ R := by
  ext i j
  simp [binaryCQAction, binaryPinch]

/-- Exact equality of admissible coefficient upper bounds for faithful pinched
tracial pairs and faithful scalar pairs. Unpinched DPI and singular closure
are separate interfaces. -/
theorem scalar_bound_iff_faithful_pinched_bound [Nonempty n]
    (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁) (η : ℝ) :
    (∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      quantumRelEntropy (omega τ₀ τ₁ p) (omega τ₀ τ₁ q) ≤ η * binaryDivergence p q) ↔
    (∀ A B : Matrix n n ℂ, FaithfulEffect A → FaithfulEffect B →
      quantumRelEntropy (cqOutput τ₀ τ₁ A) (cqOutput τ₀ τ₁ B) ≤
        η * quantumRelEntropy (pinchedState A) (pinchedState B)) := by
  constructor
  · intro h A B hA hB
    exact scalar_bound_transfer τ₀ τ₁ hτ η h hA hB
  · intro h p q hp hp1 hq hq1
    have hFp : FaithfulEffect (p • (1 : Matrix n n ℂ)) := by
      rw [← spectralState_const (1 : unitary (Matrix n n ℂ)) p]
      exact faithfulEffect_spectralState _ _ (fun _ => ⟨hp, hp1⟩)
    have hFq : FaithfulEffect (q • (1 : Matrix n n ℂ)) := by
      rw [← spectralState_const (1 : unitary (Matrix n n ℂ)) q]
      exact faithfulEffect_spectralState _ _ (fun _ => ⟨hq, hq1⟩)
    have hw := product_pair_witness (n := n) τ₀ τ₁ hτ p q hp hp1 hq hq1
    simpa only [hw.1, hw.2] using h _ _ hFp hFq

/-- Equality of all ratio upper bounds, in the exact positive-information
domains used for contraction coefficients. This is the faithful pinched core;
it assumes neither the desired physical coefficient nor a spectral entropy law. -/
theorem scalar_ratio_bound_iff_faithful_pinched_ratio_bound [Nonempty n]
    (τ₀ τ₁ : Matrix m m ℂ) (hτ : OnCommonSupport τ₀ τ₁) (η : ℝ) :
    (∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 → p ≠ q →
      quantumRelEntropy (omega τ₀ τ₁ p) (omega τ₀ τ₁ q) / binaryDivergence p q ≤ η) ↔
    (∀ A B : Matrix n n ℂ, FaithfulEffect A → FaithfulEffect B →
      0 < quantumRelEntropy (pinchedState A) (pinchedState B) →
      quantumRelEntropy (cqOutput τ₀ τ₁ A) (cqOutput τ₀ τ₁ B) /
        quantumRelEntropy (pinchedState A) (pinchedState B) ≤ η) := by
  constructor
  · intro h A B hA hB hD
    apply (div_le_iff₀ hD).mpr
    apply scalar_bound_transfer τ₀ τ₁ hτ η _ hA hB
    intro p q hp hp1 hq hq1
    by_cases hpq : p = q
    · subst q
      simp [quantumRelEntropy, rTr, binaryDivergence, hp.ne', (sub_pos.mpr hp1).ne']
    · exact (div_le_iff₀ (binaryDivergence_pos p q hp hp1 hq hq1 hpq)).mp
        (h p q hp hp1 hq hq1 hpq)
  · intro h p q hp hp1 hq hq1 hpq
    have hFp : FaithfulEffect (p • (1 : Matrix n n ℂ)) := by
      rw [← spectralState_const (1 : unitary (Matrix n n ℂ)) p]
      exact faithfulEffect_spectralState _ _ (fun _ => ⟨hp, hp1⟩)
    have hFq : FaithfulEffect (q • (1 : Matrix n n ℂ)) := by
      rw [← spectralState_const (1 : unitary (Matrix n n ℂ)) q]
      exact faithfulEffect_spectralState _ _ (fun _ => ⟨hq, hq1⟩)
    have hw := product_pair_witness (n := n) τ₀ τ₁ hτ p q hp hp1 hq hq1
    have hD : 0 < quantumRelEntropy (pinchedState (p • (1 : Matrix n n ℂ)))
        (pinchedState (q • (1 : Matrix n n ℂ))) := by
      rw [hw.1]
      exact binaryDivergence_pos p q hp hp1 hq hq1 hpq
    simpa only [hw.1, hw.2] using h _ _ hFp hFq hD

end C003B.TracialBinaryCQ
