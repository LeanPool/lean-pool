/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Ratio.ApertureTransfer

/-! # Block Det -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function Module ContinuousLinearMap
open scoped Topology InnerProductSpace InnerProduct ComplexConjugate ComplexOrder Matrix
namespace C182Ratio

open U22V C182TriadOp C182Aperture

theorem det_dependent_blockDiagonal {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (D : ∀ i, Matrix (J i) (J i) ℂ) :
    (Matrix.blockDiagonal' D).det = ∏ i, (D i).det := by
  rw [(Matrix.blockTriangular_blockDiagonal' D).det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  let e : J i ≃ {x : Σ i, J i // x.1 = i} :=
    { toFun := fun j => ⟨⟨i,j⟩,rfl⟩
      invFun := fun x => cast (congrArg J x.property) x.val.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨j,k⟩,hj⟩ => by cases hj; rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext p q
  exact Matrix.blockDiagonal'_apply_eq D i p q

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]

/-- Individual block basis, via the exact range of the marked synthesis. -/
def imageFrame (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) (i : ι)
    (j : Fin (finrank ℂ (tagImage p T i))) : H :=
  ↑(stdOrthonormalBasis ℂ (tagImage p T i) j)

omit [LinearOrder ι] in
/-- Transported diagonal deficiency, with each block represented by its
own observed range rather than by a fabricated same-size input matrix. -/
theorem support_blockDeficiency_matrix (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) :
    supportMatrix p T (p.blockDeficiency (T.comp T.adjoint)) =
      Matrix.blockDiagonal' (fun i =>
        frameMatrix (imageFrame p T i)
          (jointDeficiency (((p.P i).comp T).comp ((p.P i).comp T).adjoint))) := by
  let K := T.comp T.adjoint
  let G (i : ι) := ((p.P i).comp T).comp ((p.P i).comp T).adjoint
  have diag : supportMatrix p T (p.tagDiagonal K) =
      Matrix.blockDiagonal' (fun i => frameMatrix (imageFrame p T i) (G i)) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    let x := tagFrame p T ⟨i,u⟩
    let y := tagFrame p T ⟨j,v⟩
    have hx (r : ι) : p.P r x = if r=i then x else 0 :=
      mark_fix_tagImage p T r i (stdOrthonormalBasis ℂ (tagImage p T i) u).property
    have hy (r : ι) : p.P r y = if r=j then y else 0 :=
      mark_fix_tagImage p T r j (stdOrthonormalBasis ℂ (tagImage p T j) v).property
    have step : ⟪x,p.tagDiagonal K y⟫_ℂ =
        ∑ r, ⟪p.P r x,K (p.P r y)⟫_ℂ := by
      unfold MarkedBlocks.tagDiagonal
      rw [sum_apply,inner_sum]
      apply Finset.sum_congr rfl
      intro r _
      change ⟪x,p.P r (K (p.P r y))⟫_ℂ = _
      have e : (p.P r).adjoint = p.P r := p.selfAdjoint r
      have q := adjoint_inner_right (p.P r) x (K (p.P r y))
      rw [e] at q
      exact q
    change ⟪x,p.tagDiagonal K y⟫_ℂ = _
    rw [step,Finset.sum_eq_single i]
    · by_cases h : i=j
      · subst j
        rw [Matrix.blockDiagonal'_apply_eq]
        simp only [hx,hy]
        change ⟪x,K y⟫_ℂ = ⟪x,G i y⟫_ℂ
        have e : (p.P i).adjoint = p.P i := p.selfAdjoint i
        have hxi : p.P i x = x := tagFrame_mark p T ⟨i,u⟩
        have hyi : p.P i y = y := tagFrame_mark p T ⟨i,v⟩
        dsimp only [G]
        rw [adjoint_comp]
        change ⟪x,K y⟫_ℂ = ⟪x,p.P i (K ((p.P i).adjoint y))⟫_ℂ
        rw [e,hyi]
        have h := adjoint_inner_right (p.P i) x (K y)
        rw [e,hxi] at h
        exact h.symm
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,hy,ite_eq_right h,map_zero,inner_zero_right]
    · intro r _ hr
      rw [hx,ite_eq_right hr,inner_zero_left]
    · exact fun h => (h (Finset.mem_univ i)).elim
  rw [p.blockDeficiency_eq,supportMatrix_sub,supportMatrix_one,diag]
  rw [← Matrix.blockDiagonal'_one,← Matrix.blockDiagonal'_sub]
  congr 1
  funext i
  ext u v
  have ho : Orthonormal ℂ (imageFrame p T i) := by
    apply orthonormal_iff_ite.mpr
    exact (orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ (tagImage p T i)).orthonormal)
  have hi : (1 : Matrix (Fin (finrank ℂ (tagImage p T i))) _ ℂ) u v =
      ⟪imageFrame p T i u,imageFrame p T i v⟫_ℂ := by
    rw [Matrix.one_apply]
    exact ((orthonormal_iff_ite.mp ho) u v).symm
  change (1 : Matrix (Fin (finrank ℂ (tagImage p T i))) _ ℂ) u v -
    ⟪imageFrame p T i u,G i (imageFrame p T i v)⟫_ℂ =
    ⟪imageFrame p T i u,imageFrame p T i v - G i (imageFrame p T i v)⟫_ℂ
  rw [hi,inner_sub_right]

/-- True block determinant product, with each block matched to its own
aperture-side matrix by the same rectangular Gram equivalence. -/
theorem support_block_det_eq_marked_output (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) {J : Type*} [Fintype J] [DecidableEq J]
    (v : OrthonormalBasis J ℂ F) :
    (supportMatrix p T (p.blockDeficiency (T.comp T.adjoint))).det =
      ∏ i, (1-Matrix.gram ℂ (fun j => (p.P i).comp T (v j))).det := by
  rw [support_blockDeficiency_matrix,det_dependent_blockDiagonal]
  apply Finset.prod_congr rfl
  intro i _
  let Ti := (p.P i).comp T
  let E := tagImage p T i
  let b := stdOrthonormalBasis ℂ E
  have eqn := det_input_eq_output Ti E b v (fun x => ⟨x,rfl⟩)
  have ho : Orthonormal ℂ (imageFrame p T i) := by
    apply orthonormal_iff_ite.mpr
    exact (orthonormal_iff_ite.mp b.orthonormal)
  have h : frameMatrix (imageFrame p T i) (jointDeficiency (Ti.comp Ti.adjoint)) =
      1-frameMatrix (imageFrame p T i) (Ti.comp Ti.adjoint) := by
    ext j k
    rw [Matrix.sub_apply,Matrix.one_apply,
      ← (orthonormal_iff_ite.mp ho) j k]
    exact inner_sub_right ..
  rw [h]
  exact eqn

end C182Ratio
