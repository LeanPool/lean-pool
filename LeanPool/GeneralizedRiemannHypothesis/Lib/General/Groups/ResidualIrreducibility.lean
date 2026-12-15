/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.NumberTheory.Valuation

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of group theory (textbook or folklore).

This file: Tame pair with residually distinct conjugate eigenvalues spans all matrices of a
lattice. -/

@[expose] public section

namespace GRH

open Matrix IsLocalRing Fintype Module Submodule Set End

private lemma linearIndependent_pow_mul_pow {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {N : ℕ} {A B : End K V} {v : V} {eigenvalue : Fin N → K}
    (distinct : Function.Injective eigenvalue) (injective : Function.Injective B)
    (eigenvectors : ∀ i, HasEigenvector A (eigenvalue i) ((B ^ (i : ℕ)) v)) :
    LinearIndependent K (fun (p : Fin N × Fin N) ↦ B ^ (p.1 : ℕ) * A ^ (p.2 : ℕ)) := by
  apply Fintype.linearIndependent_iff.2
  intro c relation ⟨i, j⟩
  have independent := eigenvectors_linearIndependent' A eigenvalue distinct _ eigenvectors
  have vanish (l : Fin N) : ∑ b, c (i, b) * eigenvalue l ^ (b : ℕ) = 0 := by
    apply Fintype.linearIndependent_iff.1 independent _ _ i
    apply iterate_injective injective (l : ℕ)
    have commutePowers (a : Fin N) :
        (B ^ (l : ℕ)) ((B ^ (a : ℕ)) v) = (B ^ (a : ℕ)) ((B ^ (l : ℕ)) v) :=
      DFunLike.congr_fun (pow_mul_comm B (l : ℕ) (a : ℕ)) v
    simpa [sum_prod_type, Finset.sum_smul, mul_smul, (eigenvectors l).pow_apply,
      commutePowers] using DFunLike.congr_fun relation ((B ^ (l : ℕ)) v)
  exact congrFun (eq_zero_of_forall_index_sum_mul_pow_eq_zero distinct vanish) j

/-- Let u be an O-lattice for R of rank n, R(γ^q) = R(φ⁻¹γφ), R(γ^{qⁿ}) = R(γ), and ζ ∈ O an
eigenvalue of R(γ) with ζ^{q^i} (i < n) residually distinct. Then u(G) spans all matrices
over O and u(φ^{−n}) is scalar. -/
lemma IsLatticeIn.span_eq_top_of_tame_pair {G n} [Group G] [Fintype n] {γ φ q ℓ} [ThePrime ℓ] {O :
  CoeffRing ℓ} {R} {u : G →* Matrix n n O} {ζ : ↑O} (h : IsLatticeIn R u) (hφ : R γ ^ q =
  R (φ⁻¹ * γ * φ)) (hq : ∀ i < card n,
  ∀ j < card n, i ≠ j → ‖ζ.1 ^ q ^ i - ζ ^ q ^ j‖ = 1) (hζ : (R γ).1.charpoly.IsRoot ζ) (hγ : R (γ ^
  q ^ card n) = R γ) : Submodule.span O (range u) = ⊤ ∧ ∃ α : ↑O, u (φ⁻¹ ^ card n) = α • 1 := by
  have U {a b} (e : _ = R b) := map_injective (by simp) (h.choose_spec a ▸ e ▸ h.choose_spec b)
  let τ : G →* End (ResidueField ↑O) (n → ResidueField ↑O) :=
    (toLinAlgEquiv'.toRingHom.comp (residue ↑O).mapMatrix).toMonoidHom.comp u
  obtain ⟨v, hv⟩ := ((hasEigenvalue_iff_isRoot_charpoly (τ γ) _).2 (by
    erw [charpoly_toLin', charpoly_map]
    have rootOverLattice : (u γ).charpoly.IsRoot ζ :=
      Polynomial.IsRoot.of_map (h.charpoly_eq_map γ ▸ hζ) (by simp)
    exact rootOverLattice.map (residue ↑O))).exists_hasEigenvector
  have S k : R (γ * φ ^ k) = R (φ ^ k * γ ^ q ^ k) := by
    induction k <;> simp_all [pow_succ, pow_mul', ← mul_assoc, inv_inv (R φ) ▸ conj_pow]
  have he (j : ℕ) : HasEigenvector (τ γ)
      (residue (↑O) ζ ^ q ^ j) ((τ φ ^ j) v) := by
    refine ⟨?_, fun zero ↦ hv.2 (iterate_injective
      (Representation.apply_bijective τ φ).1 j (zero.trans (map_zero _).symm))⟩
    simpa [hv.pow_apply] using (congr(.map $(U (S j)) _ *ᵥ v) : τ _ v = τ _ v)
  let μ (i : Fin (card n)) := residue (↑O) ζ ^ q ^ (i : ℕ)
  have distinct : Function.Injective μ := .of_lt_imp_ne (by
    simp_all [μ, ← sub_ne_zero, ← map_pow, ← map_sub, O.isUnit_iff_norm_eq_one, ne_of_lt])
  have independent := linearIndependent_pow_mul_pow distinct
    (Representation.apply_bijective τ φ).1 (fun j ↦ he (j : ℕ))
  let e := (equivFin n).prodCongr (equivFin n)
  let basis := (stdBasis O n n).reindex e
  let matrices (p : Fin (card n) × Fin (card n)) := u (φ ^ (p.1 : ℕ) * γ ^ (p.2 : ℕ))
  have operators (p : Fin (card n) × Fin (card n)) :
      τ φ ^ (p.1 : ℕ) * τ γ ^ (p.2 : ℕ) = toLinAlgEquiv' ((matrices p).map (residue ↑O)) := by
    change τ φ ^ (p.1 : ℕ) * τ γ ^ (p.2 : ℕ) = τ (φ ^ (p.1 : ℕ) * γ ^ (p.2 : ℕ))
    exact ((τ.map_mul _ _).trans (congrArg₂ (· * ·) (τ.map_pow φ p.1) (τ.map_pow γ p.2))).symm
  have columns : LinearIndependent (ResidueField ↑O)
      (fun p ↦ ((basis.toMatrix matrices).map (residue ↑O)).col p) := by
    apply Fintype.linearIndependent_iff.2
    intro c relation p
    apply Fintype.linearIndependent_iff.1 independent c _ p
    ext a b
    simpa [operators, e, basis, Matrix.stdBasis, Module.Basis.toMatrix_apply, Matrix.toLin'_apply,
      Matrix.mulVec_single_one, Matrix.col_apply] using
      congrFun relation ((equivFin n) b, (equivFin n) a)
  have determinant : IsUnit (basis.det matrices) := by
    rw [basis.det_apply]
    apply IsUnit.of_map (residue ↑O)
    rw [RingHom.map_det]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (linearIndependent_col_iff_isUnit.1 columns)
  have generators := (basis.is_basis_iff_det.2 determinant).2
  have full : Submodule.span O (range u) = ⊤ :=
    eq_top_mono (span_mono (Set.range_subset_iff.2 fun _ ↦ Set.mem_range_self _)) generators
  refine ⟨full, ?_⟩
  specialize S (card n)
  simpa [eq_comm, smul_one_eq_diagonal] using (centralizer_subset generators.ge (Commute.span_left
    fun _ ⟨_, equality⟩ ↦ equality ▸ by
    simpa [matrices, commute_iff_eq, ← map_mul] using
      U (by simp_all [← commute_iff_eq, Commute.pow_pow])))

end GRH
