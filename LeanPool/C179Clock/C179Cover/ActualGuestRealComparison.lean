/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestHostTraceGram
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Appendix E: Actual Guest Real Comparison. -/

@[expose] public section
namespace C179Cover

open Matrix Module UpperHalfPlane Set A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private theorem c179_trace_basis_over_subfield
    {K : Type*} [Field K] [Algebra K ℝ] (F : IntermediateField K ℝ)
    (S : Submodule F CoverMatrix) [FiniteDimensional F S]
    (B : Basis (Fin 9) ℝ CoverMatrix) (C : Fin 9 → S)
    (hC : ∀ i, (C i).val = B i)
    (hTrace : ∀ (Y : S) (i : Fin 9), Matrix.trace (Y.val * B i) ∈ F) :
    ∃ BF : Basis (Fin 9) F S, ∀ i, BF i = C i := by
  classical
  let q0 (i : Fin 9) : S →ₗ[F] ℝ :=
    (((Matrix.traceLinearMap (Fin 3) ℝ ℝ).comp
      (LinearMap.mulRight ℝ (B i))).restrictScalars F).comp S.subtype
  let q : S →ₗ[F] (Fin 9 → F) := {
    toFun Y i := ⟨q0 i Y, hTrace Y i⟩
    map_add' Y Z := by
      funext i
      apply Subtype.ext
      exact (q0 i).map_add Y Z
    map_smul' r Y := by
      funext i
      apply Subtype.ext
      exact (q0 i).map_smul r Y
  }
  have hq : Function.Injective q := by
    intro Y Z hYZ
    apply Subtype.ext
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro X
    let L (W : CoverMatrix) : CoverMatrix →ₗ[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin 3) ℝ ℝ).comp (LinearMap.mulLeft ℝ W)
    have hL : L Y.val = L Z.val := by
      apply B.ext
      intro i
      exact congrArg (fun p : Fin 9 → F => ((p i : F) : ℝ)) hYZ
    exact LinearMap.congr_fun hL X
  have hUpper : finrank F S ≤ Fintype.card (Fin 9) :=
    (LinearMap.finrank_le_finrank_of_injective hq).trans_eq (Module.finrank_fintype_fun_eq_card F)
  have hEmbed : Function.Injective (fun r : F => r • (1 : ℝ)) := by
    intro r s hrs
    apply (algebraMap F ℝ).injective
    simpa only [Algebra.smul_def, mul_one] using hrs
  have hBR : LinearIndependent F (fun i : Fin 9 => B i) :=
    LinearIndependent.restrict_scalars hEmbed B.linearIndependent
  have hLI : LinearIndependent F C := by
    apply LinearIndependent.of_comp S.subtype
    change LinearIndependent F (fun i => (C i).val)
    rw [funext hC]
    exact hBR
  have hCard : Fintype.card (Fin 9) = finrank F S :=
    le_antisymm hLI.fintype_card_le_finrank hUpper
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hLI hCard, ?_⟩
  intro i
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hLI hCard) i

/-- The real deck basis is a basis of the finite guest span over the actual
host field too. The upper dimension bound uses the same trace Gram pairing,
not an assumption that the guest's original matrix entries lie in that field. -/
private theorem c179_same_deck_labels_host_field_basis
    (Γ Λ : Subgroup PGL(2, ℝ))
    (hFinite : FiniteDimensional (actualHostField Γ) (actualGuestFullSpan Γ Λ))
    (B : Basis (Fin 9) ℝ CoverMatrix) (g : Fin 9 → Λ)
    (hg : ∀ i, actualDeckMatrix (g i : PGL(2, ℝ)) = B i) :
    ∃ BF : Basis (Fin 9) (actualHostField Γ) (actualGuestFullSpan Γ Λ),
      ∀ i, BF i = actualGuestDeckInSpan Γ Λ (g i) := by
  classical
  let F := actualHostField Γ
  let S := actualGuestFullSpan Γ Λ
  let _ : FiniteDimensional F S := hFinite
  let C (i : Fin 9) : S := actualGuestDeckInSpan Γ Λ (g i)
  have hC (i : Fin 9) : (C i).val = B i := hg i
  have hTrace (Y : S) (i : Fin 9) : Matrix.trace (Y.val * B i) ∈ F := by
    apply actual_guest_matrix_trace_mem_host_field Γ Λ hFinite
    have hY : Y.val ∈ (actualGuestAlgebra Γ Λ).toSubmodule := by
      rw [actual_guest_algebra_toSubmodule]
      exact Y.property
    have hBi : B i ∈ (actualGuestAlgebra Γ Λ).toSubmodule := by
      rw [actual_guest_algebra_toSubmodule, ← hC i]
      exact (C i).property
    have hM : Y.val * B i ∈ (actualGuestAlgebra Γ Λ).toSubmodule :=
      (actualGuestAlgebra Γ Λ).mul_mem hY hBi
    rwa [actual_guest_algebra_toSubmodule] at hM
  exact c179_trace_basis_over_subfield F S B C hC hTrace

/-- Native real extension of the already established host-field readout.
The scalar identity is on all real 3×3 matrices, whereas the deck matching
claim has exactly the original translated word-ball-85 scope. -/
theorem original_guest_real_linear_comparison
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (t : Λ)
    (hInj : Function.Injective (actualHostScalar Γ u v))
    (hPatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v)) :
    ∃ (TF : actualGuestFullSpan Γ Λ →ₗ[actualHostField Γ] HostCoverMatrix Γ)
      (T : CoverMatrix →ₗ[ℝ] CoverMatrix),
      (∀ Y : actualGuestFullSpan Γ Λ, T Y.val = actualHostMatrixReal Γ (TF Y)) ∧
      (∀ X : CoverMatrix, coverScalar u v (T X) = coverScalar u' (t • v₀) X) ∧
      (∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
        ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
          T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ))) := by
  classical
  obtain ⟨TF, hTF, hTFMatch⟩ :=
    original_guest_F_linear_matrix_readout Γ Λ u v u' v₀ hD h0 t hInj hPatch
  have hFinite :=
    (original_guest_all_readouts_in_host_image Γ Λ u v u' v₀ hD h0 t hPatch).1
  obtain ⟨B, hB⟩ := actual_guest_real_basis_from_original_deck Λ hD
  let g (i : Fin 9) := Classical.choose (hB i)
  have hg (i : Fin 9) : actualDeckMatrix (g i : PGL(2, ℝ)) = B i :=
    Classical.choose_spec (hB i)
  obtain ⟨BF, hBF⟩ := c179_same_deck_labels_host_field_basis Γ Λ hFinite B g hg
  have hVal (i : Fin 9) : (BF i).val = B i := by
    rw [hBF i]
    exact hg i
  let F := actualHostField Γ
  let S := actualGuestFullSpan Γ Λ
  let toReal : HostCoverMatrix Γ →ₗ[F] CoverMatrix :=
    (Algebra.linearMap F ℝ).mapMatrix
  let img (i : Fin 9) := actualHostMatrixReal Γ (TF (BF i))
  let T : CoverMatrix →ₗ[ℝ] CoverMatrix := B.constr ℝ img
  have hTB (i : Fin 9) : T (B i) = img i := B.constr_basis ℝ img i
  have hExtMap : (T.restrictScalars F).comp S.subtype = toReal.comp TF := by
    apply BF.ext
    intro i
    change T (BF i).val = actualHostMatrixReal Γ (TF (BF i))
    exact (congrArg T (hVal i)).trans (hTB i)
  have hExt (Y : S) : T Y.val = actualHostMatrixReal Γ (TF Y) :=
    LinearMap.congr_fun hExtMap Y
  have hScalarMap :
      (realNativeScalarLinear u v).comp T = realNativeScalarLinear u' (t • v₀) := by
    apply B.ext
    intro i
    change coverScalar u v (T (B i)) = coverScalar u' (t • v₀) (B i)
    rw [hTB i]
    have hh := hTF (BF i)
    change coverScalar u v (actualHostMatrixReal Γ (TF (BF i))) =
      coverScalar u' (t • v₀) (BF i).val at hh
    rw [hVal i] at hh
    exact hh
  refine ⟨TF, T, hExt, fun X => LinearMap.congr_fun hScalarMap X, ?_⟩
  intro a ha
  obtain ⟨b, hd, hTb⟩ := hTFMatch a ha
  refine ⟨b, hd, ?_⟩
  calc
    _ = actualHostMatrixReal Γ (TF (actualGuestDeckInSpan Γ Λ a)) :=
      hExt (actualGuestDeckInSpan Γ Λ a)
    _ = actualHostMatrixReal Γ (hostDeckMatrixOverField Γ b) :=
      congrArg (actualHostMatrixReal Γ) hTb
    _ = _ := by
      apply Matrix.ext
      intro i j
      rfl

end
end C179Cover
