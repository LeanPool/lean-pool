/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Channel.Irreducible.InvariantProjection
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor

/-!
# Invariant-projector closure

This file isolates the normalization-free algebraic step in the sufficient
condition for canonical form from Cirac, Pérez-García, Schuch, and Verstraete,
arXiv:1606.00608, lines 253--254.

The source assumes that every orthogonal projection satisfying
\(P A^i = P A^i P\) also satisfies \(A^i P = P A^i P\).  The recursive
decomposition in `MPSTensor.exists_irreducible_blockDecomp` uses the opposite
orientation, \((1-P)A^iP=0\).  Applying the source hypothesis to \(1-P\)
shows that such a projection commutes with every tensor matrix.  This argument
does not require a left-canonical or unital normalization.

The subsequent passage from these reducing projections to primitive,
spectral-radius-one blocks is not proved here.  Its missing spectral statement
is recorded in
`docs/paper-gaps/cpsv16_projector_closure_canonical_form.tex`.
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- The invariant-projector closure condition of arXiv:1606.00608, lines
253--254: every left-invariant orthogonal projection is also right-invariant. -/
def HasInvariantProjectorClosure {β : Type*} [Fintype β]
    (A : MPTensor α β) : Prop :=
  ∀ P : Matrix β β ℂ,
    IsOrthogonalProjection P →
    (∀ i : α, P * A i = P * A i * P) →
    ∀ i : α, A i * P = P * A i * P

/-- Relabelling the bond space preserves invariant-projector closure. -/
theorem HasInvariantProjectorClosure.reindexBond {β β' : Type*}
    [Fintype β] [Fintype β']
    {A : MPTensor α β} (hA : HasInvariantProjectorClosure A) (e : β' ≃ β) :
    HasInvariantProjectorClosure (fun i ↦ (A i).submatrix e e) := by
  classical
  intro P hP hLeft i
  let Q : Matrix β β ℂ := P.submatrix e.symm e.symm
  have hQ : IsOrthogonalProjection Q := by
    refine ⟨?_, ?_⟩
    · change (P.submatrix e.symm e.symm)ᴴ = P.submatrix e.symm e.symm
      rw [Matrix.conjTranspose_submatrix, hP.1.eq]
    · change P.submatrix e.symm e.symm * P.submatrix e.symm e.symm =
        P.submatrix e.symm e.symm
      rw [Matrix.submatrix_mul_equiv, hP.2]
  have hQLeft : ∀ j, Q * A j = Q * A j * Q := by
    intro j
    have hA_sub : A j = ((A j).submatrix e e).submatrix e.symm e.symm := by
      ext r c; simp
    calc
      Q * A j = P.submatrix e.symm e.symm * ((A j).submatrix e e).submatrix e.symm e.symm := by
        rw [← hA_sub]
      _ = (P * (A j).submatrix e e).submatrix e.symm e.symm := by
        rw [Matrix.submatrix_mul_equiv]
      _ = (P * (A j).submatrix e e * P).submatrix e.symm e.symm :=
        congrArg (fun M ↦ M.submatrix e.symm e.symm) (hLeft j)
      _ = (P * (A j).submatrix e e).submatrix e.symm e.symm * P.submatrix e.symm e.symm := by
        rw [← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
      _ = Q * A j * Q := by
        rw [← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm, ← hA_sub]
  have hP_sub : P = Q.submatrix e e := by ext r c; simp [Q]
  calc
    (A i).submatrix e e * P = (A i).submatrix e e * Q.submatrix e e := by rw [← hP_sub]
    _ = (A i * Q).submatrix e e := by rw [Matrix.submatrix_mul_equiv]
    _ = (Q * A i * Q).submatrix e e := by rw [hA Q hQ hQLeft i]
    _ = (Q * A i).submatrix e e * Q.submatrix e e := by
      rw [← Matrix.submatrix_mul_equiv _ _ e e e]
    _ = Q.submatrix e e * (A i).submatrix e e * Q.submatrix e e := by
      rw [← Matrix.submatrix_mul_equiv _ _ e e e]
    _ = P * (A i).submatrix e e * P := by rw [← hP_sub]

/-- Under invariant-projector closure, every invariant orthogonal projection
reduces all tensor matrices.

This is the projection step in the sufficient condition for canonical form in
arXiv:1606.00608, lines 253--254.  It is independent of any left-canonical or
unital normalization. -/
theorem commutes_of_hasInvariantProjectorClosure_of_lowerZero
    (A : MPTensor α (Fin D)) (P : Matrix (Fin D) (Fin D) ℂ)
    (hClosure : HasInvariantProjectorClosure A)
    (hP : IsOrthogonalProjection P)
    (hLower : ∀ i : α, (1 - P) * A i * P = 0) :
    ∀ i : α, P * A i = A i * P := by
  intro i
  have hLeftComplement : ∀ j : α,
      (1 - P) * A j = (1 - P) * A j * (1 - P) := by
    intro j
    have h := hLower j
    calc
      (1 - P) * A j = (1 - P) * A j * P + (1 - P) * A j * (1 - P) := by
        noncomm_ring
      _ = (1 - P) * A j * (1 - P) := by rw [h, zero_add]
  have hRightComplement := hClosure (1 - P) hP.one_sub hLeftComplement i
  have hAP : A i * P = P * A i * P := by
    have h := hLower i
    apply eq_of_sub_eq_zero
    calc
      A i * P - P * A i * P = (1 - P) * A i * P := by noncomm_ring
      _ = 0 := h
  have hPcomp : P * (1 - P) = 0 := IsIdempotentElem.mul_one_sub_self hP.2
  have hUpper : P * A i * (1 - P) = 0 := by
    calc
      P * A i * (1 - P) = P * (A i * (1 - P)) := by noncomm_ring
      _ = P * ((1 - P) * A i * (1 - P)) := by rw [hRightComplement]
      _ = (P * (1 - P)) * A i * (1 - P) := by noncomm_ring
      _ = 0 := by rw [hPcomp, zero_mul, zero_mul]
  calc
    P * A i = P * A i * P + P * A i * (1 - P) := by noncomm_ring
    _ = P * A i * P := by rw [hUpper, add_zero]
    _ = A i * P := hAP.symm

/-- If a tensor with invariant-projector closure has a nontrivial invariant
orthogonal projection, then it has a nontrivial reducing projection.

This is the reducing-projection consequence of the sufficient condition for
canonical form in arXiv:1606.00608, lines 253--254.  The remaining spectral
step is recorded in
`docs/paper-gaps/cpsv16_projector_closure_canonical_form.tex`. -/
theorem exists_reducing_projection_of_hasInvariantProj
    (A : MPTensor α (Fin D)) (hClosure : HasInvariantProjectorClosure A)
    (hInv : Kraus.HasInvariantProj A) :
    ∃ P : Matrix (Fin D) (Fin D) ℂ,
      IsOrthogonalProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
        (∀ i : α, P * A i = A i * P) := by
  obtain ⟨P, hP, hP0, hP1, hLower⟩ := hInv
  exact ⟨P, hP, hP0, hP1,
    commutes_of_hasInvariantProjectorClosure_of_lowerZero A P hClosure hP hLower⟩

end MPSTensor
