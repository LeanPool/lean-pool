/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Ratio.TagSupport
import Mathlib.Tactic.NoncommRing

/-! # Normalized -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function Module ContinuousLinearMap
open scoped Topology InnerProductSpace InnerProduct ComplexConjugate ComplexOrder Matrix
    CStarAlgebra
namespace C182Ratio

open U22V C182TriadOp C182Aperture

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact matrix in the orthogonal tag-adapted basis of the proved support. -/
def supportMatrix (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) (B : H →L[ℂ] H) :
    Matrix (TagIndex p T) (TagIndex p T) ℂ := frameMatrix (tagFrame p T) B

omit [CompleteSpace F] in
theorem supportMatrix_one (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) :
    supportMatrix p T 1 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change ⟪tagFrame p T i, tagFrame p T j⟫_ℂ = _
  exact (orthonormal_iff_ite.mp (tagFrame_orthonormal p T)) i j

omit [CompleteSpace F] in
theorem supportMatrix_sub (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H)
    (A B : H →L[ℂ] H) : supportMatrix p T (A-B) =
      supportMatrix p T A - supportMatrix p T B := by
  ext i j
  exact inner_sub_right ..

omit [CompleteSpace F] in
theorem basisSum_on_support (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H)
    {x : H} (hx : x ∈ tagSupport p T) :
    (∑ j, ⟪tagFrame p T j,x⟫_ℂ • tagFrame p T j) = x := by
  let E := tagSupport p T
  let x' : E := ⟨x,hx⟩
  have h := congrArg (fun z : E => (z:H)) ((supportBasis p T).sum_repr' x')
  simp only [Submodule.coe_sum,Submodule.coe_smul, E, x'] at h
  convert h using 2 with j
  rw [← supportBasis_val p T j]
  rfl

omit [CompleteSpace F] in
theorem supportMatrix_mul (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H)
    (A B : H →L[ℂ] H) (hB : ∀ x ∈ tagSupport p T, B x ∈ tagSupport p T) :
    supportMatrix p T (A*B) = supportMatrix p T A * supportMatrix p T B := by
  ext i j
  let v := tagFrame p T
  have hmem : v j ∈ tagSupport p T := (frameOnSupport p T j).property
  have hsum := basisSum_on_support p T (hB (v j) hmem)
  calc
    ⟪v i,A (B (v j))⟫_ℂ =
        ⟪v i,A (∑ k, ⟪v k,B (v j)⟫_ℂ • v k)⟫_ℂ :=
      congrArg (fun z : H => ⟪v i,A z⟫_ℂ) hsum.symm
    _ = _ := by
      change _ = ∑ k, ⟪v i,A (v k)⟫_ℂ * ⟪v k,B (v j)⟫_ℂ
      simp only [map_sum,map_smul,inner_sum,inner_smul_right,mul_comm]

omit [CompleteSpace H] in
theorem preserves_of_commutes_support (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (B : H →L[ℂ] H) (hb : Commute E.starProjection B) :
    ∀ x ∈ E, B x ∈ E := by
  intro x hx
  apply E.starProjection_eq_self_iff.mp
  have h := congrArg (fun f : H →L[ℂ] H => f x) hb.eq
  change E.starProjection (B x) = B (E.starProjection x) at h
  rwa [E.starProjection_eq_self_iff.mpr hx] at h

theorem blockDeficiency_commutes_tagSupport (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) :
    Commute (tagSupport p T).starProjection (p.blockDeficiency (T.comp T.adjoint)) := by
  let J := (tagSupport p T).starProjection
  let K := T.comp T.adjoint
  have hK : Commute J K := gram_commutes_supportProjection p T
  rw [p.blockDeficiency_eq,MarkedBlocks.tagDiagonal]
  apply (Commute.one_right J).sub_right
  unfold Commute SemiconjBy
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ =>
    (((mark_commutes_supportProjection p T i).mul_right hK).mul_right
      (mark_commutes_supportProjection p T i)).eq)

theorem blockInverseRoot_commutes_tagSupport (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) :
    Commute (tagSupport p T).starProjection (p.blockInverseRoot (T.comp T.adjoint)) := by
  rw [MarkedBlocks.blockInverseRoot,CFC.rpow_def]
  exact (blockDeficiency_commutes_tagSupport p T).symm.cfc_nnreal _ |>.symm

/-- Exact finite ratio factorization on the actual tag-adapted support.
No assertion about convergence of the normalized operator trace. -/
theorem support_det_factor (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H)
    (hn : ‖T.comp T.adjoint‖ < 1) :
    let K := T.comp T.adjoint
    (supportMatrix p T (p.normalizedGram K)).det *
      (supportMatrix p T (p.blockDeficiency K)).det =
      (supportMatrix p T (jointDeficiency K)).det := by
  dsimp only
  let K : H →L[ℂ] H := T.comp T.adjoint
  let J := (tagSupport p T).starProjection
  let L := p.blockInverseRoot K
  let D := p.blockDeficiency K
  let U := jointDeficiency K
  have hK : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint _)
  have hD := p.blockDeficiency_strict K hK hn
  have hL := preserves_of_commutes_support (tagSupport p T) L
    (blockInverseRoot_commutes_tagSupport p T)
  have hU := preserves_of_commutes_support (tagSupport p T) U
    ((Commute.one_right J).sub_right (gram_commutes_supportProjection p T))
  have hD' := preserves_of_commutes_support (tagSupport p T) D
    (blockDeficiency_commutes_tagSupport p T)
  have linv : (supportMatrix p T L).det * (supportMatrix p T D).det *
      (supportMatrix p T L).det = 1 := by
    rw [← Matrix.det_mul,← Matrix.det_mul,← supportMatrix_mul p T _ _ hD',
      ← supportMatrix_mul p T _ _ hL,p.inverseRoot_mul_diag_mul_inverseRoot K hD,
      supportMatrix_one,Matrix.det_one]
  change (supportMatrix p T (L*U*L)).det * (supportMatrix p T D).det =
    (supportMatrix p T U).det
  rw [supportMatrix_mul p T _ _ hL,supportMatrix_mul p T _ _ hU,Matrix.det_mul,Matrix.det_mul]
  calc
    _ = (supportMatrix p T U).det * ((supportMatrix p T L).det *
        (supportMatrix p T D).det * (supportMatrix p T L).det) := by ring
    _ = _ := by rw [linv,mul_one]

/-- The normalized Gram on E has zero trace offset and exactly the negative
log of the finite associated determinant ratio. -/
theorem support_trace_log_factor (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H)
    (hn : ‖T.comp T.adjoint‖ < 1) :
    let K := T.comp T.adjoint
    let h := frameMatrix_posDef (tagFrame p T) (tagFrame_orthonormal p T)
      (p.normalizedGram K)
      (p.normalizedGram_strict K (nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint _)) hn)
    (∑ i, let x := h.isHermitian.eigenvalues i; x-1-Real.log x) =
      -Real.log ((supportMatrix p T (jointDeficiency K)).det.re /
        (supportMatrix p T (p.blockDeficiency K)).det.re) := by
  dsimp only
  let K := T.comp T.adjoint
  have hK : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint _)
  have hD : (supportMatrix p T (p.blockDeficiency K)).PosDef := frameMatrix_posDef
    (tagFrame p T) (tagFrame_orthonormal p T) _ (p.blockDeficiency_strict K hK hn)
  have hDr : 0 < (supportMatrix p T (p.blockDeficiency K)).det.re :=
    (Complex.pos_iff.mp hD.det_pos).1
  have hDi : (supportMatrix p T (p.blockDeficiency K)).det.im = 0 :=
    (Complex.pos_iff.mp hD.det_pos).2.symm
  have eq := congrArg Complex.re (support_det_factor p T hn)
  rw [Complex.mul_re,hDi,mul_zero,sub_zero] at eq
  have ratio : (supportMatrix p T (p.normalizedGram K)).det.re =
      (supportMatrix p T (jointDeficiency K)).det.re /
        (supportMatrix p T (p.blockDeficiency K)).det.re := (eq_div_iff hDr.ne').mpr eq
  rw [← ratio]
  have hB := frameMatrix_posDef (tagFrame p T) (tagFrame_orthonormal p T)
    (p.normalizedGram K) (p.normalizedGram_strict K hK hn)
  exact finite_traceLog_identity _ hB
    (p.marked_frame_trace K hK hn (tagFrame p T) Sigma.fst
      (tagFrame_mark p T) (tagFrame_orthonormal p T))

end C182Ratio
