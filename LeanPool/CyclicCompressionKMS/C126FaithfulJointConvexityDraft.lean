/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FaithfulModularNegLogCompressionDraft
public import LeanPool.CyclicCompressionKMS.C126ModularLogTraceDraft
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Faithful binary joint convexity from literal modular compression

The hypotheses are positive real weights and strictly positive-definite
Ri and Si. The proof derives the logarithmic identity, isometry,
compression, and spectral certificates without normalization or commutation
assumptions. The result concerns faithful relative entropy. The singular
boundary and entropy consequences are treated separately.
-/

@[expose] public section

noncomputable section
open Matrix C126ModularHSCertificatesDraft
open C126ModularHSSupermatrixJoinDraft C126ModularLogTraceDraft
open scoped BigOperators ComplexOrder MatrixOrder Matrix Kronecker Matrix.Norms.L2Operator

namespace C126FaithfulJointConvexityDraft

variable {N C : Type} [Fintype N] [DecidableEq N] [Fintype C] [DecidableEq C]

/-- Literal block embedding as a unital complex star algebra homomorphism.
The coordinate exchange puts the block label first, exactly as canonical74. -/
def twoBlockStarAlgHom :
    (Fin 2 → Matrix C C ℂ) →⋆ₐ[ℂ] Matrix (Fin 2 × C) (Fin 2 × C) ℂ :=
  { (Matrix.reindexRingEquiv ℂ (Equiv.prodComm C (Fin 2))).toRingHom.comp
      (Matrix.blockDiagonalRingHom C (Fin 2) ℂ) with
    commutes' z := by
      ext ⟨i, c⟩ ⟨j, d⟩
      change (if i = j then (algebraMap ℂ (Matrix C C ℂ) z) c d else 0) =
        (algebraMap ℂ (Matrix (Fin 2 × C) (Fin 2 × C) ℂ) z) (i, c) (j, d)
      by_cases hij : i = j
      · subst j
        by_cases hcd : c = d
        · subst d
          simp [Matrix.algebraMap_eq_diagonal]
        · simp [Matrix.algebraMap_eq_diagonal, hcd]
      · simp [Matrix.algebraMap_eq_diagonal, hij]
    map_star' B := by
      ext ⟨i, c⟩ ⟨j, d⟩
      change (if i = j then star (B i d c) else 0) =
        star (if j = i then B j d c else 0)
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, Ne.symm hij] }

@[simp] theorem twoBlockStarAlgHom_apply (B : Fin 2 → Matrix C C ℂ) :
    twoBlockStarAlgHom B = C126ModularHSSupermatrixPosDefDraft.twoBlock B := rfl

/-- Arbitrary functions, including logarithm, act blockwise on finite
Hermitian matrices. Continuity is supplied by the actual finite spectra. -/
theorem cfc_twoBlock_finite (f : ℝ → ℝ) (B : Fin 2 → Matrix C C ℂ)
    (hB : ∀ i, (B i).IsHermitian) :
    cfc f (C126ModularHSSupermatrixPosDefDraft.twoBlock B) =
      C126ModularHSSupermatrixPosDefDraft.twoBlock (fun i => cfc f (B i)) := by
  classical
  cases isEmpty_or_nonempty C with
  | inl h =>
    let := h
    exact Subsingleton.elim _ _
  | inr h =>
    let := h
    let : ContinuousFunctionalCalculus ℂ (Fin 2 → Matrix C C ℂ) IsStarNormal :=
      IsStarNormal.instContinuousFunctionalCalculus
    let : ContinuousFunctionalCalculus ℝ (Fin 2 → Matrix C C ℂ) IsSelfAdjoint :=
      IsSelfAdjoint.instContinuousFunctionalCalculus
    let φ := twoBlockStarAlgHom (C := C)
    have hself : IsSelfAdjoint B := by
      funext i
      exact hB i
    have hfinite : (⋃ i : Fin 2, spectrum ℝ (B i)).Finite :=
      Set.finite_iUnion (fun i => (B i).finite_real_spectrum)
    have hfpi : ContinuousOn f (⋃ i : Fin 2, spectrum ℝ (B i)) :=
      hfinite.continuousOn f
    have hfv : ContinuousOn f (spectrum ℝ B) := by
      rwa [Pi.spectrum_eq]
    have hp : cfc f B = fun i => cfc f (B i) :=
      cfc_map_pi (S := ℂ) (p := IsSelfAdjoint)
        (q := fun _ => IsSelfAdjoint) f B hfpi hself hB
    have hc : Continuous φ := by
      change Continuous (fun B : Fin 2 → Matrix C C ℂ =>
        C126ModularHSSupermatrixPosDefDraft.twoBlock B)
      apply continuous_pi
      intro p
      apply continuous_pi
      intro q
      by_cases hpq : p.1 = q.1
      · simp only [C126ModularHSSupermatrixPosDefDraft.twoBlock, hpq, ite_true]
        fun_prop
      · simp only [C126ModularHSSupermatrixPosDefDraft.twoBlock, hpq, ite_false]
        exact continuous_const
    have hm := StarAlgHomClass.map_cfc φ f B hfv hc hself (hself.map φ)
    rw [hp] at hm
    exact hm.symm

/-- CFC log of the canonical literal modular matrix has exactly its modular
logs on the diagonal. The inverse retains its plain transpose. -/
theorem block_modular_log (Ri Si : Fin 2 → Matrix N N ℂ)
    (hRi : ∀ i, (Ri i).PosDef) (hSi : ∀ i, (Si i).PosDef) :
    CFC.log (blockModularMatrix Si Ri) =
      C126ModularHSSupermatrixPosDefDraft.twoBlock
        (fun i => CFC.log (modularMatrix (Si i) (Ri i))) := by
  change cfc Real.log
      (C126ModularHSSupermatrixPosDefDraft.twoBlock
        (fun i => modularMatrix (Si i) (Ri i))) = _
  exact cfc_twoBlock_finite Real.log _ (fun i =>
    (C126ModularHSSupermatrixPosDefDraft.modular_posDef
      (Si i) (Ri i) (hSi i) (hRi i)).isHermitian)

/-- Source trace relative entropy on faithful finite matrices, with natural
logarithms. Positivity is required in the theorems, not hidden in the definition. -/
def relativeEntropy (R S : Matrix N N ℂ) : ℝ :=
  (Matrix.trace (R * CFC.log R) - Matrix.trace (R * CFC.log S)).re

theorem relativeEntropy_eq_trace_log_sub (R S : Matrix N N ℂ) :
    relativeEntropy R S = (Matrix.trace (R * (CFC.log R - CFC.log S))).re := by
  simp only [relativeEntropy, Matrix.mul_sub, Matrix.trace_sub]

/-- The minus sign converts the exact modular trace endpoint into relative
entropy with the required orientation D(R || S). -/
theorem neglog_root_quadratic (R S : Matrix N N ℂ)
    (hR : R.PosDef) (hS : S.PosDef) :
    (star (Matrix.vec (CFC.sqrt R)) ⬝ᵥ
      (-(CFC.log (modularMatrix S R)) *ᵥ Matrix.vec (CFC.sqrt R))).re =
        relativeEntropy R S := by
  rw [Matrix.neg_mulVec, dotProduct_neg, modular_log_trace R S hR hS]
  simp only [relativeEntropy, neg_sub]

/-- Quadratic form on the actual weighted block-root vector. -/
theorem weighted_root_neglog_quadratic
    (q : Fin 2 → ℝ) (Ri Si : Fin 2 → Matrix N N ℂ)
    (hq : ∀ i, 0 < q i)
    (hRi : ∀ i, (Ri i).PosDef) (hSi : ∀ i, (Si i).PosDef) :
    let y := stackedVec (fun i => (rootWeight q i : ℂ) • rootBlock Ri i)
    (star y ⬝ᵥ (-(CFC.log (blockModularMatrix Si Ri)) *ᵥ y)).re =
      ∑ i, q i * relativeEntropy (Ri i) (Si i) := by
  dsimp only
  rw [Matrix.neg_mulVec, dotProduct_neg, block_modular_log Ri Si hRi hSi,
    C126ModularHSSupermatrixPosDefDraft.twoBlock_quadratic]
  have hi (i : Fin 2) :
      star (fun p : N × N =>
          stackedVec (fun j => (rootWeight q j : ℂ) • rootBlock Ri j) (i, p)) ⬝ᵥ
        (CFC.log (modularMatrix (Si i) (Ri i)) *ᵥ
          fun p : N × N =>
            stackedVec (fun j => (rootWeight q j : ℂ) • rootBlock Ri j) (i, p)) =
      (q i : ℂ) *
        (Matrix.trace (Ri i * CFC.log (Si i)) -
          Matrix.trace (Ri i * CFC.log (Ri i))) := by
    have hvec : (fun p : N × N =>
        stackedVec (fun j => (rootWeight q j : ℂ) • rootBlock Ri j) (i, p)) =
          (rootWeight q i : ℂ) • Matrix.vec (CFC.sqrt (Ri i)) := rfl
    rw [hvec, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, rootWeight, Real.mul_self_sqrt (hq i).le,
      modular_log_trace (Ri i) (Si i) (hRi i) (hSi i)]
  simp only [hi, Fin.sum_univ_two, Complex.add_re, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, relativeEntropy]
  ring

omit [DecidableEq C] in
/-- Matrix order implies monotonicity of each real quadratic form. -/
theorem quadratic_re_mono (A B : Matrix C C ℂ) (hAB : A ≤ B) (x : C → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).re ≤ (star x ⬝ᵥ (B *ᵥ x)).re := by
  have h := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg x
  have hr := (Complex.nonneg_iff.mp h).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hr
  exact sub_nonneg.mp hr

omit [DecidableEq C] in
/-- Exact movement of a rectangular compression through the finite quadratic
form, using the actual conjugate transpose. -/
theorem compressed_quadratic (V : Matrix (Fin 2 × C) C ℂ)
    (A : Matrix (Fin 2 × C) (Fin 2 × C) ℂ) (x : C → ℂ) :
    star x ⬝ᵥ ((Vᴴ * A * V) *ᵥ x) =
      star (V *ᵥ x) ⬝ᵥ (A *ᵥ (V *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- Faithful binary joint convexity for the source relative entropy.
The caller supplies only positive weights and strictly positive-definite
families. The weights need not sum to one; normalized binary mixtures are
therefore a direct specialization. No commutation of Ri and Si is assumed. -/
theorem faithful_binary_joint_convexity
    (q : Fin 2 → ℝ) (Ri Si : Fin 2 → Matrix N N ℂ)
    (hq : ∀ i, 0 < q i)
    (hRi : ∀ i, (Ri i).PosDef) (hSi : ∀ i, (Si i).PosDef) :
    relativeEntropy (weighted q Ri) (weighted q Si) ≤
      ∑ i, q i * relativeEntropy (Ri i) (Si i) := by
  let V := mixMatrix (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri)
  let M := blockModularMatrix Si Ri
  let K := modular (weighted q Si) (weighted q Ri)
  let x := Matrix.vec (rootMean q Ri)
  obtain ⟨hR, hS, _, _, _, _, hneg⟩ :=
    C126FaithfulModularNegLogCompressionDraft.faithful_modular_neg_log_compression
      q Ri Si hq hRi hSi
  have hleft : (star x ⬝ᵥ (-(CFC.log K) *ᵥ x)).re =
      relativeEntropy (weighted q Ri) (weighted q Si) :=
    neglog_root_quadratic _ _ hR hS
  have hright : (star x ⬝ᵥ ((Vᴴ * (-(CFC.log M)) * V) *ᵥ x)).re =
      ∑ i, q i * relativeEntropy (Ri i) (Si i) := by
    rw [compressed_quadratic]
    change (star (mixMatrix (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri) *ᵥ
        Matrix.vec (rootMean q Ri)) ⬝ᵥ
      (-(CFC.log (blockModularMatrix Si Ri)) *ᵥ
        (mixMatrix (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri) *ᵥ
          Matrix.vec (rootMean q Ri)))).re = _
    rw [faithful_matrix_root_vector q Ri hq hRi]
    exact weighted_root_neglog_quadratic q Ri Si hq hRi hSi
  rw [← hleft, ← hright]
  exact quadratic_re_mono _ _ hneg x


end C126FaithfulJointConvexityDraft
