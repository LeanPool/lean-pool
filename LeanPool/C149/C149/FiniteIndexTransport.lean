/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundaryReindex
public import LeanPool.C149.C149.OneDimBoundary
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Transport of boundary witnesses across finite index equivalences

Matrix reindexing preserves the entropy ratio, spectral extrema, and prescribed-helper witnesses.
-/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.FiniteIndexTransport
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- Simultaneous reindexing of both matrix axes as a star-algebra equivalence. -/
def reindexStarAlgEquiv (e : a ≃ b) :
    Matrix a a ℂ ≃⋆ₐ[ℂ] Matrix b b ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e) (by
    intro A
    ext i j
    simp [Matrix.reindex_apply])

omit [DecidableEq a] [DecidableEq b] in
@[simp] theorem reindexStarAlgEquiv_apply (e : a ≃ b) (A : Matrix a a ℂ) :
    reindexStarAlgEquiv e A = Matrix.reindex e e A := rfl


omit [DecidableEq a] [DecidableEq b] in
private theorem trace_reindex (e : a ≃ b) (A : Matrix a a ℂ) :
    Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.reindex_apply]
  exact Equiv.sum_comp e.symm (fun i => A i i)

omit [DecidableEq a] [DecidableEq b] in
private theorem rTr_reindex (e : a ≃ b) (A : Matrix a a ℂ) :
    C003B.PositiveTrace.rTr (Matrix.reindex e e A) =
      C003B.PositiveTrace.rTr A := by
  simp only [C003B.PositiveTrace.rTr, trace_reindex]

private theorem cfc_reindex (e : a ≃ b) (f : ℝ → ℝ)
    {A : Matrix a a ℂ} (hA : A.IsHermitian) :
    cfc f (Matrix.reindex e e A) = Matrix.reindex e e (cfc f A) := by
  let φ := reindexStarAlgEquiv e
  have hc : Continuous φ :=
    φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hs : IsSelfAdjoint (φ A) := by
    change star (φ A) = φ A
    rw [← map_star, hA.isSelfAdjoint.star_eq]
  exact (StarAlgHomClass.map_cfc φ f A (A.finite_real_spectrum.continuousOn f)
    hc hA.isSelfAdjoint hs).symm

theorem quantumRelEntropy_reindex (e : a ≃ b)
    {A B : Matrix a a ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    C003B.QuantumEntropy.quantumRelEntropy (Matrix.reindex e e A)
      (Matrix.reindex e e B) = C003B.QuantumEntropy.quantumRelEntropy A B := by
  let φ := reindexStarAlgEquiv e
  change C003B.QuantumEntropy.quantumRelEntropy (φ A) (φ B) = _
  unfold C003B.QuantumEntropy.quantumRelEntropy C003B.QuantumEntropy.matrixLog
  change C003B.PositiveTrace.rTr ((Matrix.reindex e e A) *
    (cfc Real.log (Matrix.reindex e e A) - cfc Real.log (Matrix.reindex e e B))) = _
  rw [cfc_reindex e Real.log hA, cfc_reindex e Real.log hB]
  change C003B.PositiveTrace.rTr (φ A * (φ (cfc Real.log A) - φ (cfc Real.log B))) = _
  rw [← map_sub, ← map_mul]
  exact rTr_reindex e _


/-- Apply the helper index equivalence on both classical blocks. -/
def qEquiv (e : a ≃ b) : C149.PhysicalHS.Q a ≃ C149.PhysicalHS.Q b :=
  e.sumCongr e

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
private theorem reference_reindex (e : a ≃ b) (A B : Matrix a a ℂ) :
    C149.PhysicalHS.reference (Matrix.reindex e e A) (Matrix.reindex e e B) =
      Matrix.reindex (qEquiv e) (qEquiv e) (C149.PhysicalHS.reference A B) := by
  ext i j
  cases i <;> cases j <;>
    simp [C149.PhysicalHS.reference, qEquiv, Matrix.reindex_apply]

omit [Fintype a] [Fintype b] in
private theorem cqVectors_reindex (e : a ≃ b) (c : ℝ) :
    C149.PhysicalHS.cqVectors (k := b) c =
      Matrix.reindex (qEquiv e) (qEquiv e) (C149.PhysicalHS.cqVectors (k := a) c) := by
  ext i j
  cases i <;> cases j <;>
    simp [C149.PhysicalHS.cqVectors, qEquiv, Matrix.reindex_apply,
      Matrix.one_apply]


/-- Interpolate between a matrix and the common regularizer. -/
def mix {n : Type*}
    (ε : ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (1-ε) • A + ε • B

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
private theorem mix_reindex (e : a ≃ b) (ε : ℝ) (A B : Matrix a a ℂ) :
    mix ε (Matrix.reindex e e A) (Matrix.reindex e e B) =
      Matrix.reindex e e (mix ε A B) := by
  ext i j
  simp [mix, Matrix.reindex_apply]

private theorem output_reindex (e : a ≃ b) (c : ℝ) (A B : Matrix a a ℂ) :
    let Za := C149.PhysicalHS.cqVectors (k := a) c
    let Zb := C149.PhysicalHS.cqVectors (k := b) c
    Zb * C149.PhysicalHS.reference (Matrix.reindex e e A) (Matrix.reindex e e B) * Zbᴴ =
      Matrix.reindex (qEquiv e) (qEquiv e)
        (Za * C149.PhysicalHS.reference A B * Zaᴴ) := by
  intro Za Zb
  let φ := reindexStarAlgEquiv (qEquiv e)
  have hZ : Zb = φ Za := cqVectors_reindex e c
  have hR : C149.PhysicalHS.reference (Matrix.reindex e e A) (Matrix.reindex e e B) =
      φ (C149.PhysicalHS.reference A B) := reference_reindex e A B
  rw [hZ,hR]
  change φ Za * φ (C149.PhysicalHS.reference A B) * star (φ Za) =
    φ (Za * C149.PhysicalHS.reference A B * star Za)
  rw [← map_star, ← map_mul, ← map_mul]


private theorem mix_isHermitian {n : Type*}
    (ε : ℝ) {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (mix ε A B).IsHermitian := by
  exact (hA.smul (by rfl : IsSelfAdjoint (1-ε))).add
    (hB.smul (by rfl : IsSelfAdjoint ε))

/-- The regularized output-to-input entropy ratio for a shared signal block. -/
def boundaryRatio {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℂ) (c ε : ℝ) : ℝ :=
  let R := C149.PhysicalHS.reference C C
  let S := C149.PhysicalHS.reference A B
  let Z := C149.PhysicalHS.cqVectors (k := n) c
  C003B.QuantumEntropy.quantumRelEntropy
      (mix ε (Z*R*Zᴴ) (Z*R*Zᴴ))
      (mix ε (Z*S*Zᴴ) (Z*R*Zᴴ)) /
    C003B.QuantumEntropy.quantumRelEntropy (mix ε R R) (mix ε S R)

theorem boundaryRatio_reindex (e : a ≃ b)
    (A B C : Matrix a a ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) (c ε : ℝ) :
    boundaryRatio (Matrix.reindex e e A) (Matrix.reindex e e B)
      (Matrix.reindex e e C) c ε = boundaryRatio A B C c ε := by
  let R := C149.PhysicalHS.reference C C
  let S := C149.PhysicalHS.reference A B
  let Z := C149.PhysicalHS.cqVectors (k := a) c
  let Rb := C149.PhysicalHS.reference (Matrix.reindex e e C) (Matrix.reindex e e C)
  let Sb := C149.PhysicalHS.reference (Matrix.reindex e e A) (Matrix.reindex e e B)
  let Zb := C149.PhysicalHS.cqVectors (k := b) c
  have hR : R.PosSemidef := C149.PhysicalHS.reference_posSemidef hC hC
  have hS : S.PosSemidef := C149.PhysicalHS.reference_posSemidef hA hB
  have hRO : (Z*R*Zᴴ).PosSemidef := hR.mul_mul_conjTranspose_same Z
  have hSO : (Z*S*Zᴴ).PosSemidef := hS.mul_mul_conjTranspose_same Z
  have hRb : Rb = Matrix.reindex (qEquiv e) (qEquiv e) R := reference_reindex e C C
  have hSb : Sb = Matrix.reindex (qEquiv e) (qEquiv e) S := reference_reindex e A B
  have hROb : Zb*Rb*Zbᴴ = Matrix.reindex (qEquiv e) (qEquiv e) (Z*R*Zᴴ) :=
    output_reindex e c C C
  have hSOb : Zb*Sb*Zbᴴ = Matrix.reindex (qEquiv e) (qEquiv e) (Z*S*Zᴴ) :=
    output_reindex e c A B
  have hnum : C003B.QuantumEntropy.quantumRelEntropy
      (mix ε (Zb*Rb*Zbᴴ) (Zb*Rb*Zbᴴ))
      (mix ε (Zb*Sb*Zbᴴ) (Zb*Rb*Zbᴴ)) =
      C003B.QuantumEntropy.quantumRelEntropy
        (mix ε (Z*R*Zᴴ) (Z*R*Zᴴ))
        (mix ε (Z*S*Zᴴ) (Z*R*Zᴴ)) := by
    rw [hROb,hSOb,mix_reindex,mix_reindex]
    exact quantumRelEntropy_reindex (qEquiv e)
      (mix_isHermitian ε hRO.isHermitian hRO.isHermitian)
      (mix_isHermitian ε hSO.isHermitian hRO.isHermitian)
  have hden : C003B.QuantumEntropy.quantumRelEntropy (mix ε Rb Rb) (mix ε Sb Rb) =
      C003B.QuantumEntropy.quantumRelEntropy (mix ε R R) (mix ε S R) := by
    rw [hRb,hSb,mix_reindex,mix_reindex]
    exact quantumRelEntropy_reindex (qEquiv e)
      (mix_isHermitian ε hR.isHermitian hR.isHermitian)
      (mix_isHermitian ε hS.isHermitian hR.isHermitian)
  change C003B.QuantumEntropy.quantumRelEntropy
      (mix ε (Zb*Rb*Zbᴴ) (Zb*Rb*Zbᴴ))
      (mix ε (Zb*Sb*Zbᴴ) (Zb*Rb*Zbᴴ)) /
      C003B.QuantumEntropy.quantumRelEntropy (mix ε Rb Rb) (mix ε Sb Rb) = _
  rw [hnum,hden]
  rfl


private theorem output_matrix_reindex (e : a ≃ b) (c : ℝ)
    (X : Matrix (C149.PhysicalHS.Q a) (C149.PhysicalHS.Q a) ℂ) :
    let Za := C149.PhysicalHS.cqVectors (k := a) c
    let Zb := C149.PhysicalHS.cqVectors (k := b) c
    Zb * Matrix.reindex (qEquiv e) (qEquiv e) X * Zbᴴ =
      Matrix.reindex (qEquiv e) (qEquiv e) (Za * X * Zaᴴ) := by
  intro Za Zb
  let φ := reindexStarAlgEquiv (qEquiv e)
  have hZ : Zb = φ Za := cqVectors_reindex e c
  rw [hZ]
  change φ Za * φ X * star (φ Za) = φ (Za * X * star Za)
  rw [← map_star, ← map_mul, ← map_mul]

/-- The output-to-input entropy ratio with an explicit common regularizer. -/
def regularizedRatio {n : Type*} [Fintype n] [DecidableEq n]
    (R S N : Matrix (C149.PhysicalHS.Q n) (C149.PhysicalHS.Q n) ℂ)
    (c ε : ℝ) : ℝ :=
  let Z := C149.PhysicalHS.cqVectors (k := n) c
  C003B.QuantumEntropy.quantumRelEntropy
      (mix ε (Z*R*Zᴴ) (Z*N*Zᴴ))
      (mix ε (Z*S*Zᴴ) (Z*N*Zᴴ)) /
    C003B.QuantumEntropy.quantumRelEntropy (mix ε R N) (mix ε S N)

theorem regularizedRatio_reindex (e : a ≃ b)
    (R S N : Matrix (C149.PhysicalHS.Q a) (C149.PhysicalHS.Q a) ℂ)
    (hR : R.PosSemidef) (hS : S.PosSemidef) (hN : N.PosSemidef)
    (c ε : ℝ) :
    regularizedRatio (Matrix.reindex (qEquiv e) (qEquiv e) R)
      (Matrix.reindex (qEquiv e) (qEquiv e) S)
      (Matrix.reindex (qEquiv e) (qEquiv e) N) c ε =
      regularizedRatio R S N c ε := by
  let Z := C149.PhysicalHS.cqVectors (k := a) c
  let Zb := C149.PhysicalHS.cqVectors (k := b) c
  have hRO : (Z*R*Zᴴ).PosSemidef := hR.mul_mul_conjTranspose_same Z
  have hSO : (Z*S*Zᴴ).PosSemidef := hS.mul_mul_conjTranspose_same Z
  have hNO : (Z*N*Zᴴ).PosSemidef := hN.mul_mul_conjTranspose_same Z
  have hROb := output_matrix_reindex e c R
  have hSOb := output_matrix_reindex e c S
  have hNOb := output_matrix_reindex e c N
  unfold regularizedRatio
  dsimp only
  rw [hROb,hSOb,hNOb, mix_reindex,mix_reindex,mix_reindex,mix_reindex]
  rw [quantumRelEntropy_reindex (qEquiv e)
      (mix_isHermitian ε hRO.isHermitian hNO.isHermitian)
      (mix_isHermitian ε hSO.isHermitian hNO.isHermitian)]
  rw [quantumRelEntropy_reindex (qEquiv e)
      (mix_isHermitian ε hR.isHermitian hN.isHermitian)
      (mix_isHermitian ε hS.isHermitian hN.isHermitian)]


namespace ExactSource
open Unitary Equiv C149.PhysicalHS C149.BoundaryComplement C149.BoundaryComplementTransport
open C003B.QuantumEntropy
open scoped Topology
variable {r : Type*} [Fintype r] [DecidableEq r]
local notation "K" => C149.BoundaryComplement.H r

theorem ordered_spectral_decomposition_exact (τ : Matrix K K ℂ) (hτ : τ.PosDef)
    (hτt : (trace τ).re = 1) :
    ∃ m M t u v : ℝ, ∃ E : Matrix r r ℂ,
      ∃ U : unitary (Matrix K K ℂ),
      0 < m ∧ m ≤ M ∧ t=M+m ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧
      u^2+v^2=1 ∧ t*u^2=M ∧ t*v^2=m ∧
      E.PosDef ∧ (trace (marginal t u v E)).re=1 ∧
      τ=rotate U (marginal t u v E) ∧
      (∃ i, m = hτ.isHermitian.eigenvalues i) ∧
      (∃ j, M = hτ.isHermitian.eigenvalues j) ∧
      (∀ z, m ≤ hτ.isHermitian.eigenvalues z) ∧
      (∀ z, hτ.isHermitian.eigenvalues z ≤ M) :=
  C149.BoundaryReindex.ordered_spectral_decomposition_with_extrema τ hτ hτt



private theorem ratio_extremes (m M t u v c : ℝ)
    (hm : 0 < m) (ht : 0 < t) (htEq : t = M + m)
    (htu : t * u ^ 2 = M) (htv : t * v ^ 2 = m) :
    (1-c^2)/(1-c^2*(v^2-u^2)^2) =
      (1-c^2)/(1-c^2*((M/m-1)/(M/m+1))^2) := by
  have hdiff : v^2-u^2 = (m-M)/(M+m) := by
    rw [← htEq]
    apply (eq_div_iff (ne_of_gt ht)).2
    nlinarith [htu,htv]
  have hk : (M/m-1)/(M/m+1) = (M-m)/(M+m) := by
    have hne : M+m ≠ 0 := by rw [← htEq]; exact ne_of_gt ht
    field_simp
  rw [hdiff,hk]
  congr 1
  ring


/-- Interpolate an exact-source endpoint with its regularizer. -/
def mix {n : Type*}
    (ε : ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (1-ε) • A+ε • B

/-- Source DRE23 Section 3: for every prescribed faithful trace-one helper
of dimension at least two, actual finite-dimensional fixed endpoints and a
faithful common regularizer attain the extreme-eigenvalue boundary b_K. -/
theorem prescribed_extreme_ratio_exact (τ : Matrix K K ℂ) (hτ : τ.PosDef)
    (hτt : (trace τ).re = 1) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ m M t u v : ℝ, ∃ E : Matrix r r ℂ,
      ∃ U : unitary (Matrix K K ℂ),
      0 < m ∧ m ≤ M ∧ t=M+m ∧
      (∀ z, m ≤ hτ.isHermitian.eigenvalues z) ∧
      (∀ z, hτ.isHermitian.eigenvalues z ≤ M) ∧
      (∃ im iM, m = hτ.isHermitian.eigenvalues im ∧ M = hτ.isHermitian.eigenvalues iM) ∧
      (let A := rotate U (upperBlock t u v E)
       let B := rotate U (lowerBlock t u v E)
       let C := rotate U (signalBlock t u v E)
       let R := reference C C
       let S := reference A B
       let Z := cqVectors (k:=K) c
       A.PosSemidef ∧ B.PosSemidef ∧ C.PosDef ∧
       A+B=τ ∧ C+C=τ ∧
       Tendsto (fun ε : ℝ =>
         quantumRelEntropy (mix ε (Z*R*Zᴴ) (Z*R*Zᴴ))
           (mix ε (Z*S*Zᴴ) (Z*R*Zᴴ)) /
         quantumRelEntropy (mix ε R R) (mix ε S R))
         (𝓝[Set.Ioi 0] 0)
         (𝓝 ((1-c^2)/(1-c^2*((M/m-1)/(M/m+1))^2)))) := by
  obtain ⟨m,M,t,u,v,E,U,hm,hmM,htEq,ht,hu,hv,hs,htu,htv,hE,htrace,
    hspec,him,hIM,hmin,hmax⟩ := ordered_spectral_decomposition_exact τ hτ hτt
  refine ⟨m, M, t, u, v, E, U, hm, hmM, htEq, hmin, hmax,
    ⟨him.choose, hIM.choose, him.choose_spec, hIM.choose_spec⟩, ?_⟩
  let A := rotate U (upperBlock t u v E)
  let B := rotate U (lowerBlock t u v E)
  let C := rotate U (signalBlock t u v E)
  let R := reference C C
  let S := reference A B
  let Z := cqVectors (k:=K) c
  have h := rotated_direct_sum_ratio U c t u v hc hc1 ht hu hv hs E hE htrace
  rcases h with ⟨hA,hB,hC,hAB,hCC,_,hratio⟩
  refine ⟨hA,hB,hC,hAB.trans hspec.symm,hCC.trans hspec.symm,?_⟩
  rw [← ratio_extremes m M t u v c hm ht htEq htu htv]
  exact hratio


end ExactSource

variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

omit [Nonempty k] in
private theorem extrema_reindex {r : Type*} [Fintype r] [DecidableEq r]
    (e : C149.BoundaryComplement.H r ≃ k) (τ : Matrix k k ℂ)
    (hτ : τ.PosDef)
    (m M : ℝ)
    (him : ∃ i, m = (hτ.submatrix e.injective).isHermitian.eigenvalues i)
    (hIM : ∃ i, M = (hτ.submatrix e.injective).isHermitian.eigenvalues i)
    (hmin : ∀ z, m ≤ (hτ.submatrix e.injective).isHermitian.eigenvalues z)
    (hmax : ∀ z, (hτ.submatrix e.injective).isHermitian.eigenvalues z ≤ M) :
    (∃ i, m = hτ.isHermitian.eigenvalues i) ∧
    (∃ i, M = hτ.isHermitian.eigenvalues i) ∧
    (∀ z, m ≤ hτ.isHermitian.eigenvalues z) ∧
    (∀ z, hτ.isHermitian.eigenvalues z ≤ M) := by
  let τ0 : Matrix (C149.BoundaryComplement.H r) (C149.BoundaryComplement.H r) ℂ :=
    Matrix.reindex e.symm e.symm τ
  have hτ0 : τ0.PosDef := by
    change (τ.submatrix e e).PosDef
    exact hτ.submatrix e.injective
  have hspec : spectrum ℝ τ = spectrum ℝ τ0 := by
    have heq := AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℝ ℂ e) τ0
    simpa [τ0] using heq
  have hmatch : hτ0.isHermitian.eigenvalues =
      (hτ.submatrix e.injective).isHermitian.eigenvalues := rfl
  constructor
  · obtain ⟨i,hi⟩ := him
    have hs : m ∈ spectrum ℝ τ0 := by
      rw [hi, ← hmatch]
      exact hτ0.isHermitian.eigenvalues_mem_spectrum_real i
    have hs' : m ∈ spectrum ℝ τ := hspec.symm ▸ hs
    obtain ⟨j,hj⟩ := hτ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hs'
    exact ⟨j,hj.symm⟩
  constructor
  · obtain ⟨i,hi⟩ := hIM
    have hs : M ∈ spectrum ℝ τ0 := by
      rw [hi, ← hmatch]
      exact hτ0.isHermitian.eigenvalues_mem_spectrum_real i
    have hs' : M ∈ spectrum ℝ τ := hspec.symm ▸ hs
    obtain ⟨j,hj⟩ := hτ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hs'
    exact ⟨j,hj.symm⟩
  constructor
  · intro z
    have hs : hτ.isHermitian.eigenvalues z ∈ spectrum ℝ τ :=
      hτ.isHermitian.eigenvalues_mem_spectrum_real z
    have hs0 : hτ.isHermitian.eigenvalues z ∈ spectrum ℝ τ0 := hspec ▸ hs
    obtain ⟨j,hj⟩ := hτ0.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hs0
    rw [← hj,hmatch]
    exact hmin j
  · intro z
    have hs : hτ.isHermitian.eigenvalues z ∈ spectrum ℝ τ :=
      hτ.isHermitian.eigenvalues_mem_spectrum_real z
    have hs0 : hτ.isHermitian.eigenvalues z ∈ spectrum ℝ τ0 := hspec ▸ hs
    obtain ⟨j,hj⟩ := hτ0.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hs0
    rw [← hj,hmatch]
    exact hmax j


omit [Nonempty k] in
/-- Coordinate-free content of the DRE23 high-information fixed-endpoint witness,
transported from an explicit `Fin 2 ⊕ r` helper to any equivalent helper index.
The displayed source extrema remain the extrema of the reindexed prescribed marginal. -/
theorem prescribed_extreme_ratio_on_equiv {r : Type*}
    (e : C149.BoundaryComplement.H r ≃ k)
    (τ : Matrix k k ℂ) (hτ : τ.PosDef) (hτt : (Matrix.trace τ).re = 1)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ m M : ℝ, ∃ A B C : Matrix k k ℂ,
      0 < m ∧ m ≤ M ∧
      (∃ i, m = hτ.isHermitian.eigenvalues i) ∧
      (∃ i, M = hτ.isHermitian.eigenvalues i) ∧
      (∀ z, m ≤ hτ.isHermitian.eigenvalues z) ∧
      (∀ z, hτ.isHermitian.eigenvalues z ≤ M) ∧
      A.PosSemidef ∧ B.PosSemidef ∧ C.PosDef ∧
      A+B=τ ∧ C+C=τ ∧
      Tendsto (fun ε : ℝ => boundaryRatio A B C c ε)
        (𝓝[Set.Ioi 0] 0)
        (𝓝 ((1-c^2)/(1-c^2*((M/m-1)/(M/m+1))^2))) := by
  classical
  let _ := Fintype.ofInjective (fun i : r => e (.inr i)) (e.injective.comp Sum.inr_injective)
  let τ0 : Matrix (C149.BoundaryComplement.H r) (C149.BoundaryComplement.H r) ℂ :=
    Matrix.reindex e.symm e.symm τ
  have hτ0 : τ0.PosDef := by
    change (τ.submatrix e e).PosDef
    exact hτ.submatrix e.injective
  have hτ0t : (Matrix.trace τ0).re = 1 := by
    simpa only [τ0, trace_reindex] using hτt
  obtain ⟨m,M,t,u,v,E,U,hm,hmM,_,hmin,hmax,hattain,hrest⟩ :=
    ExactSource.prescribed_extreme_ratio_exact τ0 hτ0 hτ0t c hc hc1
  obtain ⟨im,iM,him,hIM⟩ := hattain
  have htargets := extrema_reindex e τ hτ m M ⟨im,him⟩ ⟨iM,hIM⟩ hmin hmax
  rcases htargets with ⟨himk,hIMk,hmink,hmaxk⟩
  let A0 := C149.BoundaryComplementTransport.rotate U
    (C149.BoundaryComplement.upperBlock t u v E)
  let B0 := C149.BoundaryComplementTransport.rotate U
    (C149.BoundaryComplement.lowerBlock t u v E)
  let C0 := C149.BoundaryComplementTransport.rotate U
    (C149.BoundaryComplement.signalBlock t u v E)
  change A0.PosSemidef ∧ B0.PosSemidef ∧ C0.PosDef ∧ A0+B0=τ0 ∧
      C0+C0=τ0 ∧ _ at hrest
  rcases hrest with ⟨hA0,hB0,hC0,hAB0,hCC0,hratio0⟩
  let A := Matrix.reindex e e A0
  let B := Matrix.reindex e e B0
  let C := Matrix.reindex e e C0
  refine ⟨m,M,A,B,C,hm,hmM,himk,hIMk,hmink,hmaxk,?_,?_,?_,?_,?_,?_⟩
  · change (A0.submatrix e.symm e.symm).PosSemidef
    exact hA0.submatrix e.symm
  · change (B0.submatrix e.symm e.symm).PosSemidef
    exact hB0.submatrix e.symm
  · change (C0.submatrix e.symm e.symm).PosDef
    exact hC0.submatrix e.symm.injective
  · change Matrix.reindex e e A0 + Matrix.reindex e e B0 = τ
    calc
      _ = Matrix.reindex e e (A0+B0) := by ext i j; simp [Matrix.reindex_apply]
      _ = Matrix.reindex e e τ0 := by rw [hAB0]
      _ = τ := by exact (Matrix.reindex e.symm e.symm).symm_apply_apply τ
  · change Matrix.reindex e e C0 + Matrix.reindex e e C0 = τ
    calc
      _ = Matrix.reindex e e (C0+C0) := by ext i j; simp [Matrix.reindex_apply]
      _ = Matrix.reindex e e τ0 := by rw [hCC0]
      _ = τ := by exact (Matrix.reindex e.symm e.symm).symm_apply_apply τ
  · change Tendsto (fun ε : ℝ => boundaryRatio A0 B0 C0 c ε)
      (𝓝[Set.Ioi 0] 0) _ at hratio0
    have heq : (fun ε : ℝ => boundaryRatio A B C c ε) =
        (fun ε : ℝ => boundaryRatio A0 B0 C0 c ε) := by
      funext ε
      exact boundaryRatio_reindex e A0 B0 C0 hA0 hB0 hC0.posSemidef c ε
    rw [heq]
    exact hratio0


private theorem fin1_trace_one_eq_one (τ : Matrix (Fin 1) (Fin 1) ℂ)
    (hτ : τ.IsHermitian) (hτt : (Matrix.trace τ).re = 1) : τ = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  have he : (τ 0 0).re = 1 := by simpa [Matrix.trace] using hτt
  have hc : star (τ 0 0) = τ 0 0 := by
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun X : Matrix (Fin 1) (Fin 1) ℂ => X 0 0) hτ
  apply Complex.ext
  · simpa using he
  · change (τ 0 0).im = (1:ℂ).im
    simp only [Complex.one_im]
    have hm := congrArg Complex.im hc
    simp only [Complex.star_def, Complex.conj_im] at hm
    linarith


omit [Nonempty k] in
theorem prescribed_one_dim_ratio_on_equiv
    (e : Fin 1 ≃ k) (τ : Matrix k k ℂ)
    (hτ : τ.PosDef) (hτt : (Matrix.trace τ).re = 1)
    (c : ℝ) (hpos : 0 < c) (hc1 : c < 1) :
    ∃ A B C D : Matrix k k ℂ,
      ∃ N : Matrix (C149.PhysicalHS.Q k) (C149.PhysicalHS.Q k) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ D.PosSemidef ∧
      N.PosDef ∧ A+B=τ ∧ C+D=τ ∧
      Tendsto (fun ε : ℝ => regularizedRatio
        (C149.PhysicalHS.reference C D) (C149.PhysicalHS.reference A B) N c ε)
        (𝓝[Set.Ioi 0] 0) (𝓝 (1-c^2)) := by
  let τ0 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.reindex e.symm e.symm τ
  have hτ0 : τ0.PosDef := by
    change (τ.submatrix e e).PosDef
    exact hτ.submatrix e.injective
  have hτ0t : (Matrix.trace τ0).re = 1 := by
    simpa only [τ0, trace_reindex] using hτt
  have hτ01 : τ0 = 1 := fin1_trace_one_eq_one τ0 hτ0.isHermitian hτ0t
  let A0 : Matrix (Fin 1) (Fin 1) ℂ := 1
  let B0 : Matrix (Fin 1) (Fin 1) ℂ := 0
  let C0 : Matrix (Fin 1) (Fin 1) ℂ := 0
  let D0 : Matrix (Fin 1) (Fin 1) ℂ := 1
  let N0 : Matrix (C149.PhysicalHS.Q (Fin 1)) (C149.PhysicalHS.Q (Fin 1)) ℂ :=
    (1/2 : ℝ) • 1
  obtain ⟨hA0,hB0,hC0,hD0,_,_,hN0,hratio0⟩ :=
    C149.OneDimBoundary.prescribed_one_dim_boundary c hpos hc1
  change Tendsto (fun ε : ℝ => regularizedRatio
      (C149.PhysicalHS.reference C0 D0) (C149.PhysicalHS.reference A0 B0) N0 c ε)
      (𝓝[Set.Ioi 0] 0) (𝓝 (1-c^2)) at hratio0
  let A := Matrix.reindex e e A0
  let B := Matrix.reindex e e B0
  let C := Matrix.reindex e e C0
  let D := Matrix.reindex e e D0
  let N := Matrix.reindex (qEquiv e) (qEquiv e) N0
  refine ⟨A,B,C,D,N,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (A0.submatrix e.symm e.symm).PosSemidef
    exact hA0.submatrix e.symm
  · change (B0.submatrix e.symm e.symm).PosSemidef
    exact hB0.submatrix e.symm
  · change (C0.submatrix e.symm e.symm).PosSemidef
    exact hC0.submatrix e.symm
  · change (D0.submatrix e.symm e.symm).PosSemidef
    exact hD0.submatrix e.symm
  · change (N0.submatrix (qEquiv e).symm (qEquiv e).symm).PosDef
    exact hN0.submatrix (qEquiv e).symm.injective
  · change Matrix.reindex e e A0 + Matrix.reindex e e B0 = τ
    calc
      _ = Matrix.reindex e e (A0+B0) := by ext i j; simp [Matrix.reindex_apply]
      _ = Matrix.reindex e e τ0 := by simp [A0,B0,hτ01]
      _ = τ := by exact (Matrix.reindex e.symm e.symm).symm_apply_apply τ
  · change Matrix.reindex e e C0 + Matrix.reindex e e D0 = τ
    calc
      _ = Matrix.reindex e e (C0+D0) := by ext i j; simp [Matrix.reindex_apply]
      _ = Matrix.reindex e e τ0 := by simp [C0,D0,hτ01]
      _ = τ := by exact (Matrix.reindex e.symm e.symm).symm_apply_apply τ
  · have hR0 : (C149.PhysicalHS.reference C0 D0).PosSemidef :=
      C149.PhysicalHS.reference_posSemidef hC0 hD0
    have hS0 : (C149.PhysicalHS.reference A0 B0).PosSemidef :=
      C149.PhysicalHS.reference_posSemidef hA0 hB0
    have heq : (fun ε : ℝ => regularizedRatio
        (C149.PhysicalHS.reference C D) (C149.PhysicalHS.reference A B) N c ε) =
        (fun ε : ℝ => regularizedRatio
        (C149.PhysicalHS.reference C0 D0) (C149.PhysicalHS.reference A0 B0) N0 c ε) := by
      funext ε
      rw [show C149.PhysicalHS.reference C D =
        Matrix.reindex (qEquiv e) (qEquiv e) (C149.PhysicalHS.reference C0 D0) from
        reference_reindex e C0 D0]
      rw [show C149.PhysicalHS.reference A B =
        Matrix.reindex (qEquiv e) (qEquiv e) (C149.PhysicalHS.reference A0 B0) from
        reference_reindex e A0 B0]
      exact regularizedRatio_reindex e _ _ _ hR0 hS0 hN0.posSemidef c ε
    rw [heq]
    exact hratio0


omit [DecidableEq k] in
theorem finite_index_split :
    (∃ _ : Fin 1 ≃ k, True) ∨
    ∃ _ : (Fin 2 ⊕ Fin (Fintype.card k - 2)) ≃ k, True := by
  by_cases h : Fintype.card k = 1
  · left
    exact ⟨Fintype.equivOfCardEq (by simpa using h.symm), trivial⟩
  · right
    have hp : 2 ≤ Fintype.card k := by
      have hpos := Fintype.card_pos_iff.mpr ‹Nonempty k›
      omega
    have hc : Fintype.card (Fin 2 ⊕ Fin (Fintype.card k - 2)) = Fintype.card k := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    exact ⟨Fintype.equivOfCardEq hc, trivial⟩


omit [Nonempty k] in
theorem prescribed_extreme_ratio_card_ge_two
    (hcard : 2 ≤ Fintype.card k)
    (τ : Matrix k k ℂ) (hτ : τ.PosDef) (hτt : (Matrix.trace τ).re = 1)
    (c : ℝ) (hpos : 0 < c) (hc1 : c < 1) :
    ∃ m M : ℝ, ∃ A B C : Matrix k k ℂ,
      0 < m ∧ m ≤ M ∧
      (∃ i, m = hτ.isHermitian.eigenvalues i) ∧
      (∃ i, M = hτ.isHermitian.eigenvalues i) ∧
      (∀ z, m ≤ hτ.isHermitian.eigenvalues z) ∧
      (∀ z, hτ.isHermitian.eigenvalues z ≤ M) ∧
      A.PosSemidef ∧ B.PosSemidef ∧ C.PosDef ∧
      A+B=τ ∧ C+C=τ ∧
      Tendsto (fun ε : ℝ => boundaryRatio A B C c ε)
        (𝓝[Set.Ioi 0] 0)
        (𝓝 ((1-c^2)/(1-c^2*((M/m-1)/(M/m+1))^2))) := by
  have hc : Fintype.card (Fin 2 ⊕ Fin (Fintype.card k - 2)) = Fintype.card k := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : (Fin 2 ⊕ Fin (Fintype.card k - 2)) ≃ k := Fintype.equivOfCardEq hc
  exact prescribed_extreme_ratio_on_equiv e τ hτ hτt c hpos hc1

end C149.FiniteIndexTransport
