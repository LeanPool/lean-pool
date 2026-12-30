/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Projection.IsometricProjectorTransport
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Orthogonal range projectors in finite coordinate spaces

For any subspace `S` of a finite-dimensional complex coordinate space `ι → ℂ`,
`Matrix.coordinateRangeProjector S` is the matrix representing the orthogonal projection onto `S`
in the standard orthonormal basis, together with its self-adjoint projection, range,
orthogonality, and coordinate-map properties. These are the local range projectors whose
complements form the canonical parent interactions of Schuch, Cirac, and Pérez-García
(arXiv:1001.3807).

## Main results

* `Matrix.coordinateSubspaceES`, `Matrix.coordinateRangeProjector` — the Euclidean subspace and
  standard-basis matrix of the orthogonal projection onto a coordinate subspace.
* `Matrix.coordinateRangeProjector_isStarProjection`,
  `Matrix.coordinateRangeProjector_mulVec_eq_self_iff`, `Matrix.range_coordinateRangeProjector`,
  `Matrix.eq_coordinateRangeProjector_of_range` — self-adjoint projection property, fixed-point
  and range characterization, and uniqueness from range.
* `Matrix.coordinateRangeProjector_conjTranspose`, `Matrix.coordinateRangeProjector_mul_self`,
  `Matrix.toEuclideanLin_coordinateRangeProjector` — Hermiticity, idempotence, and Euclidean
  action.
* `Matrix.coordinateRangeProjector_mulVec_of_orthog`,
  `Matrix.coordinateRangeProjector_mul_eq_zero` — annihilation of orthogonal vectors and
  vanishing products for mutually orthogonal subspaces.
* `Matrix.coordinateRangeProjector_mulVecLin_eq_conj`,
  `Matrix.coordinateRangeProjector_mulVecLin_mul_self`,
  `Matrix.coordinateRangeProjector_mulVecLin_eq_one_sub_orthogonal`,
  `Matrix.eq_coordinateRangeProjector_mulVecLin_of_isSymmetricProjection` — conjugation by the
  coordinate equivalence, idempotence, orthogonal-complement decomposition, and uniqueness of
  the coordinate linear map from Euclidean symmetry and range.

The helper `Submodule.hasOrthogonalProjection_of_finiteDimensional` was moved from TNLean,
`TNLean/MPS/Tensor/GroundSpace/ParentHamiltonian.lean` at commit `fd7e3b7d7c` (Apache-2.0).
-/

@[expose] public section

open scoped Matrix

/-- Every subspace of a finite-dimensional inner product space has an orthogonal projection.
The helper applies to every subspace, so that rewriting a subspace under
`Submodule.starProjection`, such as the image of a local ground space, keeps the instance argument
well typed. -/
theorem Submodule.hasOrthogonalProjection_of_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (K : Submodule 𝕜 E) : K.HasOrthogonalProjection :=
  haveI : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K
  Submodule.HasOrthogonalProjection.ofCompleteSpace K

attribute [local instance] Submodule.hasOrthogonalProjection_of_finiteDimensional

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- A coordinate subspace equipped with the standard physical inner product. -/
noncomputable def coordinateSubspaceES (S : Submodule ℂ (ι → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  S.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap

/-- Orthogonal projection onto a subspace in the standard coordinate basis. -/
noncomputable def coordinateRangeProjector (S : Submodule ℂ (ι → ℂ)) : Matrix ι ι ℂ := by
  classical
  exact Matrix.toEuclideanLin.symm (coordinateSubspaceES S).starProjection.toLinearMap

/-- The coordinate range projector is an orthogonal projector. -/
theorem coordinateRangeProjector_isStarProjection (S : Submodule ℂ (ι → ℂ)) :
    IsStarProjection (coordinateRangeProjector S) := by
  classical
  exact (coordinateSubspaceES S).isStarProjection_starProjectionMatrix

/-- A vector is fixed by the coordinate projector exactly when it lies in the subspace. -/
theorem coordinateRangeProjector_mulVec_eq_self_iff (S : Submodule ℂ (ι → ℂ)) (x : ι → ℂ) :
    coordinateRangeProjector S *ᵥ x = x ↔ x ∈ S := by
  classical
  have hact : WithLp.toLp 2 (coordinateRangeProjector S *ᵥ x) =
      (coordinateSubspaceES S).starProjection (WithLp.toLp 2 x) := by
    change Matrix.toEuclideanLin (coordinateRangeProjector S) (WithLp.toLp 2 x) = _
    rw [coordinateRangeProjector, LinearEquiv.apply_symm_apply]
    rfl
  constructor
  · intro h
    have hh := congrArg (WithLp.toLp 2) h
    rw [hact, Submodule.starProjection_eq_self_iff] at hh
    simpa [coordinateSubspaceES] using hh
  · intro hx
    apply (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.injective
    change WithLp.toLp 2 (coordinateRangeProjector S *ᵥ x) = WithLp.toLp 2 x
    rw [hact, Submodule.starProjection_eq_self_iff]
    simpa [coordinateSubspaceES] using hx

/-- The coordinate projector has exactly the prescribed range. -/
theorem range_coordinateRangeProjector (S : Submodule ℂ (ι → ℂ)) :
    (coordinateRangeProjector S).mulVecLin.range = S := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply (coordinateRangeProjector_mulVec_eq_self_iff S _).mp
    change coordinateRangeProjector S *ᵥ (coordinateRangeProjector S *ᵥ y) = _
    rw [Matrix.mulVec_mulVec, (coordinateRangeProjector_isStarProjection S).isIdempotentElem.eq]
    rfl
  · intro h
    exact ⟨x, (coordinateRangeProjector_mulVec_eq_self_iff S x).mpr h⟩

/-- Every orthogonal projector with the prescribed coordinate range equals this one. -/
theorem eq_coordinateRangeProjector_of_range {P : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (S : Submodule ℂ (ι → ℂ))
    (hr : P.mulVecLin.range = S) : P = coordinateRangeProjector S :=
  matrix_eq_of_isStarProjection_range_eq hP (coordinateRangeProjector_isStarProjection S)
    (hr.trans (range_coordinateRangeProjector S).symm)

/-- The coordinate range projector of a subspace is Hermitian. -/
theorem coordinateRangeProjector_conjTranspose (S : Submodule ℂ (ι → ℂ)) :
    (coordinateRangeProjector S)ᴴ = coordinateRangeProjector S :=
  (coordinateRangeProjector_isStarProjection S).isSelfAdjoint.star_eq

/-- The coordinate range projector of a subspace is idempotent. -/
theorem coordinateRangeProjector_mul_self (S : Submodule ℂ (ι → ℂ)) :
    coordinateRangeProjector S * coordinateRangeProjector S = coordinateRangeProjector S :=
  (coordinateRangeProjector_isStarProjection S).isIdempotentElem.eq

/-- In Euclidean coordinates, the coordinate range projector acts as the orthogonal projection
onto `coordinateSubspaceES S`. -/
theorem toEuclideanLin_coordinateRangeProjector [inst : DecidableEq ι]
    (S : Submodule ℂ (ι → ℂ)) :
    Matrix.toEuclideanLin (coordinateRangeProjector S) =
      (coordinateSubspaceES S).starProjection.toLinearMap := by
  obtain rfl : inst = Classical.decEq ι := Subsingleton.elim _ _
  classical
  exact LinearEquiv.apply_symm_apply Matrix.toEuclideanLin _

/-- The coordinate range projector annihilates every vector orthogonal to the subspace in the
standard inner product `⟨η, ξ⟩ = star η ⬝ᵥ ξ`. -/
theorem coordinateRangeProjector_mulVec_of_orthog {S : Submodule ℂ (ι → ℂ)} {ξ : ι → ℂ}
    (horth : ∀ η ∈ S, star η ⬝ᵥ ξ = 0) :
    coordinateRangeProjector S *ᵥ ξ = 0 := by
  classical
  have hmem : WithLp.toLp 2 ξ ∈ (coordinateSubspaceES S)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rcases hu with ⟨η, hη, rfl⟩
    exact horth η hη
  rw [← Submodule.ker_starProjection (coordinateSubspaceES S)] at hmem
  have happly : Matrix.toEuclideanLin (coordinateRangeProjector S) (WithLp.toLp 2 ξ) = 0 := by
    rw [toEuclideanLin_coordinateRangeProjector]
    exact hmem
  exact congrArg WithLp.ofLp happly

/-- Coordinate range projectors onto mutually orthogonal subspaces have zero product. -/
theorem coordinateRangeProjector_mul_eq_zero {S₁ S₂ : Submodule ℂ (ι → ℂ)}
    (horth : ∀ η₁ ∈ S₁, ∀ η₂ ∈ S₂, star η₁ ⬝ᵥ η₂ = 0) :
    coordinateRangeProjector S₁ * coordinateRangeProjector S₂ = 0 := by
  apply Matrix.ext_iff_mulVec.2
  intro ξ
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  have hmem₂ : coordinateRangeProjector S₂ *ᵥ ξ ∈ S₂ := by
    have h : coordinateRangeProjector S₂ *ᵥ ξ ∈
        (coordinateRangeProjector S₂).mulVecLin.range :=
      ⟨ξ, rfl⟩
    rwa [range_coordinateRangeProjector] at h
  exact coordinateRangeProjector_mulVec_of_orthog fun η₁ hη₁ ↦ horth η₁ hη₁ _ hmem₂

/-- As a linear endomorphism of `ι → ℂ`, the coordinate range projector is the conjugate of the
Euclidean orthogonal projection onto `coordinateSubspaceES S` by `WithLp.linearEquiv`. -/
theorem coordinateRangeProjector_mulVecLin_eq_conj (S : Submodule ℂ (ι → ℂ)) :
    (coordinateRangeProjector S).mulVecLin =
      (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap.comp
        ((coordinateSubspaceES S).starProjection.toLinearMap.comp
          (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap) := by
  classical
  apply LinearMap.ext
  intro v
  exact congrArg WithLp.ofLp
    (LinearMap.congr_fun (toEuclideanLin_coordinateRangeProjector S) (WithLp.toLp 2 v))

/-- The coordinate linear map of a coordinate range projector is idempotent. -/
theorem coordinateRangeProjector_mulVecLin_mul_self (S : Submodule ℂ (ι → ℂ)) :
    (coordinateRangeProjector S).mulVecLin * (coordinateRangeProjector S).mulVecLin =
      (coordinateRangeProjector S).mulVecLin := by
  rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, coordinateRangeProjector_mul_self]

/-- The coordinate linear map of a coordinate range projector is the complement of the conjugated
orthogonal projection onto `(coordinateSubspaceES S)ᗮ`. -/
theorem coordinateRangeProjector_mulVecLin_eq_one_sub_orthogonal (S : Submodule ℂ (ι → ℂ)) :
    (coordinateRangeProjector S).mulVecLin =
      1 - (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap.comp
        ((coordinateSubspaceES S)ᗮ.starProjection.toLinearMap.comp
          (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap) := by
  rw [coordinateRangeProjector_mulVecLin_eq_conj]
  apply LinearMap.ext
  intro v
  change (WithLp.linearEquiv 2 ℂ (ι → ℂ))
      ((coordinateSubspaceES S).starProjection ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm v)) =
    v - (WithLp.linearEquiv 2 ℂ (ι → ℂ))
      ((coordinateSubspaceES S)ᗮ.starProjection ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm v))
  rw [Submodule.starProjection_orthogonal_val]
  simp

/-- A coordinate linear endomorphism whose Euclidean conjugate is a symmetric projection with range
`S` equals `(coordinateRangeProjector S).mulVecLin`. -/
theorem eq_coordinateRangeProjector_mulVecLin_of_isSymmetricProjection
    {T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {S : Submodule ℂ (ι → ℂ)}
    (hT : ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap.comp
        (T.comp (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap)).IsSymmetricProjection)
    (hr : LinearMap.range T = S) :
    T = (coordinateRangeProjector S).mulVecLin := by
  classical
  let P : Matrix ι ι ℂ := LinearMap.toMatrix' T
  have hP_mulVecLin : P.mulVecLin = T := LinearMap.mulVecLin_toMatrix' T
  have hP_euc : Matrix.toEuclideanLin P =
      (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap.comp
        (T.comp (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap) := by
    ext v i
    exact congrFun (LinearMap.congr_fun hP_mulVecLin (WithLp.ofLp v)) i
  have hP_proj : IsStarProjection P :=
    Matrix.isSymmetricProjection_toEuclideanLin_iff.mp (hP_euc.symm ▸ hT)
  have hP_eq : P = coordinateRangeProjector S :=
    eq_coordinateRangeProjector_of_range hP_proj S (by rwa [hP_mulVecLin])
  rw [← hP_mulVecLin, hP_eq]

end Matrix
