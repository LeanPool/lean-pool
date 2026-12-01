/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.InverseDualLayer
public import LeanPool.C149.C149.FiniteIndexTransport
public import LeanPool.C149.C149.BlockProfileJoin

/-!
DRE26 finite-index and ascending spectral transport checkpoint. It transports
the inclusive spectral cutoff, Gram support, and trace under one finite-index
reindexing, and pairs reversed eigenvalues with the same eigenvector-column
permutation. Physical cutoff/mass joins and source equation (12) are separate.
-/

@[expose] public section



noncomputable section
open Matrix Unitary C003B.QuantumEntropy
open scoped MatrixOrder ComplexOrder

namespace C149.DRE26SpectralTransport

variable {a b : Type*} [Fintype a] [Fintype b]
  [DecidableEq a] [DecidableEq b]

/-- Reindex matrices along the coordinate equivalence as a star-algebra equivalence. -/
def φ (e : a ≃ b) : Matrix a a ℂ ≃⋆ₐ[ℂ] Matrix b b ℂ :=
  C149.FiniteIndexTransport.reindexStarAlgEquiv e

omit [DecidableEq a] [DecidableEq b] in
theorem trace_reindex (e : a ≃ b) (A : Matrix a a ℂ) :
    Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.reindex_apply]
  exact Equiv.sum_comp e.symm (fun i => A i i)

omit [DecidableEq a] [DecidableEq b] in
theorem rTr_reindex (e : a ≃ b) (A : Matrix a a ℂ) :
    C003B.PositiveTrace.rTr (Matrix.reindex e e A) =
      C003B.PositiveTrace.rTr A := by
  simp only [C003B.PositiveTrace.rTr, trace_reindex]

theorem cfc_reindex (e : a ≃ b) (f : ℝ → ℝ)
    {A : Matrix a a ℂ} (hA : A.IsHermitian) :
    cfc f (Matrix.reindex e e A) = Matrix.reindex e e (cfc f A) := by
  let ψ := φ e
  have hc : Continuous ψ :=
    ψ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hs : IsSelfAdjoint (ψ A) := by
    change star (ψ A) = ψ A
    rw [← map_star, hA.isSelfAdjoint.star_eq]
  exact (StarAlgHomClass.map_cfc ψ f A (A.finite_real_spectrum.continuousOn f)
    hc hA.isSelfAdjoint hs).symm

theorem lowProjection_eq_cfc
    {H : Matrix a a ℂ} (hH : H.IsHermitian) (t : ℝ) :
    C149.SpectralGap.lowSpectralProjection hH t =
      cfc (fun x : ℝ => if x ≤ t then 1 else 0) H := by
  rw [hH.cfc_eq]
  unfold C149.SpectralGap.lowSpectralProjection C003B.BlockGap.spectralProjection
    Matrix.IsHermitian.cfc
  congr 1
  ext i j
  by_cases hi : hH.eigenvalues i ≤ t <;>
    simp [Matrix.diagonal, hi, Finset.mem_filter, Function.comp_def]

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem reindexHermitian (e : a ≃ b)
    {A : Matrix a a ℂ} (hA : A.IsHermitian) :
    (Matrix.reindex e e A).IsHermitian :=
  hA.reindex e

theorem lowProjection_reindex (e : a ≃ b)
    {A : Matrix a a ℂ} (hA : A.IsHermitian) (t : ℝ) :
    C149.SpectralGap.lowSpectralProjection (reindexHermitian e hA) t =
      Matrix.reindex e e (C149.SpectralGap.lowSpectralProjection hA t) := by
  rw [lowProjection_eq_cfc, lowProjection_eq_cfc]
  exact cfc_reindex e (fun x : ℝ => if x ≤ t then 1 else 0) hA

theorem gramSupportProjection_reindex (e : a ≃ b)
    (D : Matrix a a ℂ) :
    C149.SpectralGapConcrete.gramSupportProjection (Matrix.reindex e e D) =
      Matrix.reindex e e (C149.SpectralGapConcrete.gramSupportProjection D) := by
  let ψ := φ e
  have hgram : Matrix.reindex e e (D * Dᴴ) =
      Matrix.reindex e e D * (Matrix.reindex e e D)ᴴ := by
    change ψ (D * star D) = ψ D * star (ψ D)
    rw [map_mul, map_star]
  unfold C149.SpectralGapConcrete.gramSupportProjection
  rw [lowProjection_eq_cfc, lowProjection_eq_cfc]
  rw [← hgram, cfc_reindex e (fun x : ℝ => if x ≤ 0 then 1 else 0)
    (Matrix.posSemidef_self_mul_conjTranspose D).isHermitian]
  change 1 - ψ (cfc (fun x : ℝ => if x ≤ 0 then 1 else 0) (D * Dᴴ)) =
    ψ (1 - cfc (fun x : ℝ => if x ≤ 0 then 1 else 0) (D * Dᴴ))
  rw [map_sub, map_one]

variable {n : ℕ}

/-- Once one unitary is paired with its ascending eigenvalues, the source's
inclusive low cutoff is exactly the full diagonal cutoff for every real
threshold, including ties and empty/full selections. -/
theorem lowProjection_eq_orderedCutoff
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : S.IsHermitian)
    (lam : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hdiag : S = (E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ)
    (eps : ℝ) :
    C149.SpectralGap.lowSpectralProjection hS eps =
      (E : Matrix _ _ ℂ) * C149.InverseDualQR.cutoffProjection lam eps *
        (E : Matrix _ _ ℂ)ᴴ := by
  rw [lowProjection_eq_cfc hS eps, hdiag]
  change cfc (fun x : ℝ => if x ≤ eps then 1 else 0)
      (conjStarAlgAut ℂ _ E (realDiagonal lam)) = _
  rw [cfc_unitary_conjugate _ _ (realDiagonal_isHermitian _), cfc_realDiagonal]
  rw [conjStarAlgAut_apply]
  have hcut : realDiagonal ((fun x : ℝ => if x ≤ eps then 1 else 0) ∘ lam) =
      C149.InverseDualQR.cutoffProjection lam eps := by
    ext i j
    by_cases h : lam i ≤ eps <;>
      simp [realDiagonal, C149.InverseDualQR.cutoffProjection, Matrix.diagonal_apply, h]
  rw [hcut]
  simp [star_eq_conjTranspose]

/-- One equivalence reverses both the spectral eigenvalue index and the
matching eigenvector column index; it must not sort the values alone. -/
noncomputable def ascendingEquiv (a : Type*) [Fintype a] :
    a ≃ Fin (Fintype.card a) := by
  let e₀ : Fin (Fintype.card a) ≃ a :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  exact e₀.symm.trans Fin.revPerm

/-- The Hermitian eigenvalues in ascending order. -/
noncomputable def ascendingValues {a : Type*} [Fintype a] [DecidableEq a]
    {S : Matrix a a ℂ} (hS : S.IsHermitian) :
    Fin (Fintype.card a) → ℝ := fun i => hS.eigenvalues₀ i.rev

theorem ascendingValues_mono {a : Type*} [Fintype a] [DecidableEq a]
    {S : Matrix a a ℂ} (hS : S.IsHermitian) :
    Monotone (ascendingValues hS) := by
  intro i j hij
  have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
  exact hS.eigenvalues₀_antitone hrev

private theorem ascendingValues_pair {a : Type*} [Fintype a] [DecidableEq a]
    {S : Matrix a a ℂ} (hS : S.IsHermitian)
    (i : Fin (Fintype.card a)) :
    hS.eigenvalues ((ascendingEquiv a).symm i) = ascendingValues hS i := by
  simp [Matrix.IsHermitian.eigenvalues, ascendingEquiv, ascendingValues]

/-- The eigenvector unitary in the same ascending coordinates as the eigenvalues. -/
noncomputable def ascendingUnitary {a : Type*}
    [Fintype a] [DecidableEq a]
    {S : Matrix a a ℂ} (hS : S.IsHermitian) :
    Matrix.unitaryGroup (Fin (Fintype.card a)) ℂ := by
  let ψ := φ (ascendingEquiv a)
  let U := hS.eigenvectorUnitary
  refine ⟨ψ U, ?_⟩
  rw [Unitary.mem_iff]
  constructor
  · change star (ψ U) * ψ U = 1
    rw [← map_star, ← map_mul, Unitary.coe_star_mul_self, map_one]
  · change ψ U * star (ψ U) = 1
    rw [← map_star, ← map_mul]
    simpa [star_eq_conjTranspose] using
      congrArg ψ (Unitary.coe_mul_star_self U)

private theorem ascending_realDiagonal {a : Type*}
    [Fintype a] [DecidableEq a]
    {S : Matrix a a ℂ} (hS : S.IsHermitian) :
    Matrix.reindex (ascendingEquiv a) (ascendingEquiv a)
      (realDiagonal hS.eigenvalues) =
      realDiagonal (ascendingValues hS) := by
  ext i j
  simp [realDiagonal, Matrix.reindex_apply, Matrix.diagonal_apply,
    ascendingValues_pair hS]

/-- The same reverse permutation on rows and spectral columns gives an
ascending diagonalization. No distinct-eigenvalue assumption is used. -/
theorem ascending_diagonalization {a : Type*}
    [Fintype a] [DecidableEq a]
    {S : Matrix a a ℂ} (hS : S.IsHermitian) :
    Matrix.reindex (ascendingEquiv a) (ascendingEquiv a) S =
      (ascendingUnitary hS : Matrix _ _ ℂ) *
        realDiagonal (ascendingValues hS) *
        (ascendingUnitary hS : Matrix _ _ ℂ)ᴴ := by
  let ψ := φ (ascendingEquiv a)
  let U := hS.eigenvectorUnitary
  have hspec : S = (U : Matrix a a ℂ) * realDiagonal hS.eigenvalues * Uᴴ := by
    simpa [realDiagonal, Function.comp_def, star_eq_conjTranspose,
      Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
  change ψ S = _
  calc
    ψ S = ψ ((U : Matrix a a ℂ) * realDiagonal hS.eigenvalues * Uᴴ) :=
      congrArg ψ hspec
    _ = (ascendingUnitary hS : Matrix _ _ ℂ) *
        realDiagonal (ascendingValues hS) *
        (ascendingUnitary hS : Matrix _ _ ℂ)ᴴ := by
      change ψ (U * realDiagonal hS.eigenvalues * star U) = _
      rw [map_mul, map_mul, Unitary.coe_star, map_star]
      change ψ U * ψ (realDiagonal hS.eigenvalues) * star (ψ U) = _
      have hdiagR : ψ (realDiagonal hS.eigenvalues) =
          realDiagonal (ascendingValues hS) := ascending_realDiagonal hS
      rw [hdiagR]
      simp [ascendingUnitary, ψ, φ, U, star_eq_conjTranspose]


end C149.DRE26SpectralTransport
