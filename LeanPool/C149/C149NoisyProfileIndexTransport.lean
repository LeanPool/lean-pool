/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PhysicalProfileSupremum
public import LeanPool.C149.C149.FiniteIndexTransport
public import LeanPool.C149.C149DRE44OnePlane

/-! Literal finite helper-coordinate transport for the NEW27 physical profile.
Both full coherent PSD inputs, ordinary extended support cost (including top),
exact/budget domains, and actual noisy output values are transported together.
No faithful-reference, marginal trace, positivity of x, or boundedness premise
is imposed. Preparations are arbitrary PSD qubit matrices and remain unchanged.
Sources: DRE39 section 0, DRE41 sections 0/2, DRE44 Proposition 44.1. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.DRE44.NoisyProfileIndexTransport
open C003B.QuantumEntropy C003B.TracialBinaryCQ C003B.SupportedRegularization
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder
open C149.FiniteIndexTransport C149.DRE44.PhysicalProfileSupremum

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- Lift `e` to the joint indices by fixing the binary label and transporting the helper index. -/
def jointEquiv (e : a ≃ b) : Fin 2 × a ≃ Fin 2 × b :=
  (Equiv.refl (Fin 2)).prodCongr e

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem reindex_posSemidef {A : Matrix a a ℂ}
    (hA : A.PosSemidef) (e : a ≃ b) :
    (Matrix.reindex e e A).PosSemidef := hA.submatrix e.symm

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem reindex_back (e : a ≃ b) (A : Matrix a a ℂ) :
    Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
  ext i j
  simp [Matrix.reindex_apply]

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem helperMarginal_reindex (e : a ≃ b)
    (R : Matrix (Fin 2 × a) (Fin 2 × a) ℂ) :
    helperMarginal (Matrix.reindex (jointEquiv e) (jointEquiv e) R) =
      Matrix.reindex e e (helperMarginal R) := by
  ext i j
  simp [helperMarginal, jointEquiv, Matrix.reindex_apply]

theorem kernelSupported_reindex
    (e : a ≃ b) {A B : Matrix a a ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : KernelSupported A B hB) :
    KernelSupported (Matrix.reindex e e A) (Matrix.reindex e e B)
      (reindex_posSemidef hB e) := by
  obtain ⟨q,hq,hAB⟩ := C003B.TracialAllState.kernelSupported_exists_le_smul hA hB hs
  refine C003B.TracialAllState.kernelSupported_of_le_smul
    (reindex_posSemidef hA e) (reindex_posSemidef hB e) (c := q) ?_
  have hpos : (q • B-A).PosSemidef := Matrix.le_iff.mp hAB
  have hpos' := reindex_posSemidef hpos e
  have hsub : q • Matrix.reindex e e B-Matrix.reindex e e A =
      Matrix.reindex e e (q • B-A) := by
    ext i j
    simp [Matrix.reindex_apply]
  exact Matrix.le_iff.mpr (hsub ▸ hpos')

theorem kernelSupported_reindex_iff (e : a ≃ b) {A B : Matrix a a ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    KernelSupported (Matrix.reindex e e A) (Matrix.reindex e e B)
      (reindex_posSemidef hB e) ↔ KernelSupported A B hB := by
  constructor
  · intro hs
    have h := kernelSupported_reindex e.symm (reindex_posSemidef hA e)
      (reindex_posSemidef hB e) hs
    simpa only [reindex_back] using h
  · exact kernelSupported_reindex e hA hB

/-- Both full matrices are reindexed; coherent label entries are retained. -/
def pairReindex (e : a ≃ b) (P : PSDPair a) : PSDPair b where
  comparison := Matrix.reindex (jointEquiv e) (jointEquiv e) P.comparison
  reference := Matrix.reindex (jointEquiv e) (jointEquiv e) P.reference
  comparison_psd := reindex_posSemidef P.comparison_psd (jointEquiv e)
  reference_psd := reindex_posSemidef P.reference_psd (jointEquiv e)

/-- Literal extended-real equality includes unsupported singular pairs at top. -/
theorem extendedInputCost_pairReindex (e : a ≃ b) (P : PSDPair a) :
    extendedInputCost (pairReindex e P) = extendedInputCost P := by
  classical
  unfold extendedInputCost
  have hs := kernelSupported_reindex_iff (jointEquiv e) P.comparison_psd P.reference_psd
  have he := quantumRelEntropy_reindex (jointEquiv e)
    P.comparison_psd.isHermitian P.reference_psd.isHermitian
  change (if KernelSupported (Matrix.reindex (jointEquiv e) (jointEquiv e) P.comparison)
    (Matrix.reindex (jointEquiv e) (jointEquiv e) P.reference)
    (reindex_posSemidef P.reference_psd (jointEquiv e)) then
    (quantumRelEntropy (Matrix.reindex (jointEquiv e) (jointEquiv e) P.comparison)
      (Matrix.reindex (jointEquiv e) (jointEquiv e) P.reference):EReal) else ⊤) = _
  rw [hs,he]

theorem pairReindex_admissible (e : a ≃ b) (tau : Matrix a a ℂ)
    (mode : InputMode) (x : ℝ) (P : PSDPair a)
    (hP : P ∈ admissiblePairs tau mode x) :
    pairReindex e P ∈ admissiblePairs (Matrix.reindex e e tau) mode x := by
  refine ⟨?_,?_,?_⟩
  · change helperMarginal (Matrix.reindex (jointEquiv e) (jointEquiv e) P.comparison) = _
    rw [helperMarginal_reindex,hP.1]
  · change helperMarginal (Matrix.reindex (jointEquiv e) (jointEquiv e) P.reference) = _
    rw [helperMarginal_reindex,hP.2.1]
  · cases mode <;> simpa only [extendedInputCost_pairReindex] using hP.2.2

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem physicalLabelBlock_reindex (e : a ≃ b)
    (R : Matrix (Fin 2 × a) (Fin 2 × a) ℂ) (i : Fin 2) :
    physicalLabelBlock (Matrix.reindex (jointEquiv e) (jointEquiv e) R) i =
      Matrix.reindex e e (physicalLabelBlock R i) := by
  ext j k
  rfl

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem preparedOutput_reindex (e : a ≃ b)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ) (A0 A1 : Matrix a a ℂ) :
    preparedOutput sigma0 sigma1 (Matrix.reindex e e A0) (Matrix.reindex e e A1) =
      Matrix.reindex (e.sumCongr e) (e.sumCongr e)
        (preparedOutput sigma0 sigma1 A0 A1) := by
  ext i j
  cases i <;> cases j <;>
    simp [preparedOutput,lift,coordinate,Matrix.reindex_apply,Matrix.kroneckerMap_apply]

theorem noisyOutputValue_pairReindex (e : a ≃ b)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hsigma0 : sigma0.PosSemidef) (hsigma1 : sigma1.PosSemidef) (P : PSDPair a) :
    noisyOutputValue sigma0 sigma1 (pairReindex e P) = noisyOutputValue sigma0 sigma1 P := by
  have hout {R : Matrix (Fin 2 × a) (Fin 2 × a) ℂ} (hR : R.PosSemidef) :
      (preparedOutput sigma0 sigma1 (physicalLabelBlock R 0)
        (physicalLabelBlock R 1)).PosSemidef :=
    (lift_posSemidef hsigma0 (hR.submatrix _)).add
      (lift_posSemidef hsigma1 (hR.submatrix _))
  unfold noisyOutputValue
  change quantumRelEntropy
    (preparedOutput sigma0 sigma1
      (physicalLabelBlock (Matrix.reindex (jointEquiv e) (jointEquiv e) P.comparison) 0)
      (physicalLabelBlock (Matrix.reindex (jointEquiv e) (jointEquiv e) P.comparison) 1))
    (preparedOutput sigma0 sigma1
      (physicalLabelBlock (Matrix.reindex (jointEquiv e) (jointEquiv e) P.reference) 0)
      (physicalLabelBlock (Matrix.reindex (jointEquiv e) (jointEquiv e) P.reference) 1)) = _
  simp only [physicalLabelBlock_reindex,preparedOutput_reindex]
  exact quantumRelEntropy_reindex (e.sumCongr e)
    (hout P.comparison_psd).isHermitian (hout P.reference_psd).isHermitian

theorem noisyOutputValues_reindex_forward (e : a ≃ b)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hsigma0 : sigma0.PosSemidef) (hsigma1 : sigma1.PosSemidef)
    (tau : Matrix a a ℂ) (mode : InputMode) (x : ℝ) :
    noisyOutputValues sigma0 sigma1 tau mode x ⊆
      noisyOutputValues sigma0 sigma1 (Matrix.reindex e e tau) mode x := by
  rintro y ⟨P,hP,hy⟩
  exact ⟨pairReindex e P,pairReindex_admissible e tau mode x P hP,
    (noisyOutputValue_pairReindex e sigma0 sigma1 hsigma0 hsigma1 P).trans hy⟩

/-- Equality of the complete actual output-value sets for both input modes. -/
theorem noisyOutputValues_reindex (e : a ≃ b)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hsigma0 : sigma0.PosSemidef) (hsigma1 : sigma1.PosSemidef)
    (tau : Matrix a a ℂ) (mode : InputMode) (x : ℝ) :
    noisyOutputValues sigma0 sigma1 (Matrix.reindex e e tau) mode x =
      noisyOutputValues sigma0 sigma1 tau mode x := by
  apply Set.Subset.antisymm
  · have h := noisyOutputValues_reindex_forward e.symm sigma0 sigma1 hsigma0 hsigma1
      (Matrix.reindex e e tau) mode x
    simpa only [reindex_back] using h
  · exact noisyOutputValues_reindex_forward e sigma0 sigma1 hsigma0 hsigma1 tau mode x

theorem noisyProfile_reindex (e : a ≃ b)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hsigma0 : sigma0.PosSemidef) (hsigma1 : sigma1.PosSemidef)
    (tau : Matrix a a ℂ) (mode : InputMode) (x : ℝ) :
    noisyProfile sigma0 sigma1 (Matrix.reindex e e tau) mode x =
      noisyProfile sigma0 sigma1 tau mode x :=
  congrArg sSup (noisyOutputValues_reindex e sigma0 sigma1 hsigma0 hsigma1 tau mode x)

/-- The ordered two-point equivalence sends the p entry to the left copy. -/
def qubitHelperEquiv : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m:=1) (n:=1)).symm

theorem tau_reindex_repeatedHelper (p q : ℝ) :
    Matrix.reindex qubitHelperEquiv qubitHelperEquiv (C149.DRE44OnePlane.tau p q) =
      C149.TwoEigenvalueGeometricWrapper.repeatedHelper 1 p q := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => fin_cases i; fin_cases j; simp [qubitHelperEquiv,Matrix.reindex_apply,
        C149.DRE44OnePlane.tau,C149.DRE44OnePlane.liftR,C149.DRE43LocalCandidate.dMat,
        C149.TwoEigenvalueGeometricWrapper.repeatedHelper,finSumFinEquiv]
    | inr j => fin_cases i; fin_cases j; simp [qubitHelperEquiv,Matrix.reindex_apply,
        C149.DRE44OnePlane.tau,C149.DRE44OnePlane.liftR,C149.DRE43LocalCandidate.dMat,
        C149.TwoEigenvalueGeometricWrapper.repeatedHelper,finSumFinEquiv]
  | inr i =>
    cases j with
    | inl j => fin_cases i; fin_cases j; simp [qubitHelperEquiv,Matrix.reindex_apply,
        C149.DRE44OnePlane.tau,C149.DRE44OnePlane.liftR,C149.DRE43LocalCandidate.dMat,
        C149.TwoEigenvalueGeometricWrapper.repeatedHelper,finSumFinEquiv]
    | inr j => fin_cases i; fin_cases j; simp [qubitHelperEquiv,Matrix.reindex_apply,
        C149.DRE44OnePlane.tau,C149.DRE44OnePlane.liftR,C149.DRE43LocalCandidate.dMat,
        C149.TwoEigenvalueGeometricWrapper.repeatedHelper,finSumFinEquiv]

theorem qubit_noisyOutputValues_eq (p q : ℝ)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hsigma0 : sigma0.PosSemidef) (hsigma1 : sigma1.PosSemidef)
    (mode : InputMode) (x : ℝ) :
    noisyOutputValues sigma0 sigma1
      (C149.TwoEigenvalueGeometricWrapper.repeatedHelper 1 p q) mode x =
    noisyOutputValues sigma0 sigma1 (C149.DRE44OnePlane.tau p q) mode x := by
  rw [← tau_reindex_repeatedHelper]
  exact noisyOutputValues_reindex qubitHelperEquiv sigma0 sigma1 hsigma0 hsigma1 _ mode x

theorem qubit_noisyProfile_eq (p q : ℝ)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hsigma0 : sigma0.PosSemidef) (hsigma1 : sigma1.PosSemidef)
    (mode : InputMode) (x : ℝ) :
    noisyProfile sigma0 sigma1
      (C149.TwoEigenvalueGeometricWrapper.repeatedHelper 1 p q) mode x =
    noisyProfile sigma0 sigma1 (C149.DRE44OnePlane.tau p q) mode x :=
  congrArg sSup (qubit_noisyOutputValues_eq p q sigma0 sigma1 hsigma0 hsigma1 mode x)

end C149.DRE44.NoisyProfileIndexTransport
