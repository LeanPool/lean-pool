/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.TypeStar

/-!
# Projection matrices and ranges in Euclidean coordinates

An orthogonal projection matrix is the matrix of the orthogonal projection
onto its actual range. Rectangular ranges are transported from ordinary
function coordinates to Euclidean coordinates by the existing linear
equivalence. These identities support ALVV, arXiv:1602.08828v2,
Definition `d:close`, lines 469–474, and collective trimming,
Definition `def:trimming`, lines 648–655. Matrix multiplication becomes composition of
Euclidean linear maps (`Matrix.toEuclideanLin_mul`).
-/

@[expose] public section

namespace Matrix

/-- The existing Euclidean coordinate equivalence transports the ordinary
matrix range exactly to the Euclidean matrix range. Used for collective
trimming in ALVV, arXiv:1602.08828v2, Definition `def:trimming`, lines 648–655. -/
theorem range_toEuclideanLin_eq_map_range_mulVecLin {m n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    LinearMap.range (toEuclideanLin A) =
      (LinearMap.range A.mulVecLin).map
        (WithLp.linearEquiv 2 ℂ (m → ℂ)).symm.toLinearMap := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨A *ᵥ WithLp.ofLp y, ⟨WithLp.ofLp y, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨WithLp.toLp 2 z, rfl⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Multiplicativity of `Matrix.toEuclideanLin`: matrix multiplication becomes
composition of Euclidean linear maps. -/
theorem toEuclideanLin_mul (A B : Matrix n n ℂ) :
    toEuclideanLin (A * B) = (toEuclideanLin A).comp (toEuclideanLin B) := by
  change Matrix.toLin (EuclideanSpace.basisFun n ℂ).toBasis
      (EuclideanSpace.basisFun n ℂ).toBasis (A * B) = _
  exact Matrix.toLin_mul (EuclideanSpace.basisFun n ℂ).toBasis
    (EuclideanSpace.basisFun n ℂ).toBasis
    (EuclideanSpace.basisFun n ℂ).toBasis A B

/-- The matrix of the orthogonal projection onto the range of an actual
orthogonal projection matrix is that same matrix. Extracted unchanged
from the closeness event proof; used in ALVV, arXiv:1602.08828v2,
Definition `d:close`, lines 469–474. -/
theorem projectionMatrix_range_of_isStarProjection
    (P : {P : Matrix n n ℂ // IsStarProjection P}) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (LinearMap.range (Matrix.toEuclideanLin P.val)).starProjection = P.val := by
  obtain ⟨_, heq⟩ := isStarProjection_iff_eq_starProjection_range.mp
    (P.property.map (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)))
  exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm_apply_eq.mpr heq.symm

/-- Hermitian idempotent matrices with the same range are equal.

This is the uniqueness fact used to identify the projector onto the
ground-space intersection in arXiv:1606.00608, Appendix D.2, Definition D.2,
lines 2205--2218, with the product projector in lines 2279--2289. -/
theorem hermitian_idempotent_eq_of_range_eq
    {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Matrix I I ℂ)
    (hSherm : S.IsHermitian) (hSidem : S * S = S)
    (hTherm : T.IsHermitian) (hTidem : T * T = T)
    (hrange : LinearMap.range (toLin' S) =
      LinearMap.range (toLin' T)) :
    S = T := by
  rw [toLin'_apply', toLin'_apply'] at hrange
  have hS : IsIdempotentElem S.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, hSidem]
  have hT : IsIdempotentElem T.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, hTidem]
  have hST : S * T = T := by
    apply toLin'.injective
    rw [toLin'_apply', toLin'_apply', mulVecLin_mul]
    exact (LinearMap.IsIdempotentElem.comp_eq_right_iff hS _).2 hrange.symm.le
  have hTS : T * S = S := by
    apply toLin'.injective
    rw [toLin'_apply', toLin'_apply', mulVecLin_mul]
    exact (LinearMap.IsIdempotentElem.comp_eq_right_iff hT _).2 hrange.le
  have hTS' : T * S = T := by
    have h := congrArg Matrix.conjTranspose hST
    simpa only [Matrix.conjTranspose_mul, hSherm.eq, hTherm.eq] using h
  exact hTS.symm.trans hTS'

end Matrix
