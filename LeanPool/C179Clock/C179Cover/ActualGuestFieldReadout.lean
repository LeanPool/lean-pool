/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualTranslatedGuestRank81
public import LeanPool.C179Clock.C179Cover.ActualHostScalarImage
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Appendix E: Actual Guest Field Readout. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set Module A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The span of the original guest deck matrices over the actual host field. -/
def actualGuestFullSpan (Γ Λ : Subgroup PGL(2, ℝ)) : Submodule (actualHostField Γ) CoverMatrix :=
  Submodule.span (actualHostField Γ)
    (Set.range (fun g : Λ => actualDeckMatrix (g : PGL(2, ℝ))))

/-- Use the inherited module structure without unfolding the full guest span during synthesis. -/
scoped instance (priority := high) actualGuestFullSpanModule
    (Γ Λ : Subgroup PGL(2, ℝ)) :
    Module (actualHostField Γ) (actualGuestFullSpan Γ Λ) :=
  Submodule.module (actualGuestFullSpan Γ Λ)

/-- An original guest deck matrix viewed as an element of its host-field span. -/
def actualGuestDeckInSpan (Γ Λ : Subgroup PGL(2, ℝ)) (g : Λ) : actualGuestFullSpan Γ Λ :=
  ⟨actualDeckMatrix (g : PGL(2, ℝ)), Submodule.subset_span ⟨g, rfl⟩⟩

theorem original_guest_all_readouts_in_host_image
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (t : Λ)
    (hPatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v)) :
    FiniteDimensional (actualHostField Γ) (actualGuestFullSpan Γ Λ) ∧
    finrank (actualHostField Γ) (actualGuestFullSpan Γ Λ) ≤ 81 ∧
    ∀ Y : actualGuestFullSpan Γ Λ,
      coverScalar u' (t • v₀) Y.val ∈ actualHostScalarImage Γ u v := by
  obtain ⟨hFinite, hRank⟩ := actual_translated_guest_rank81 Γ Λ u v u' v₀ hD h0 t hPatch
  let _ : FiniteDimensional (actualHostField Γ) (nativeGuestWordSpan Γ Λ v₀ D 81) := hFinite
  have he : nativeGuestWordSpan Γ Λ v₀ D 81 = actualGuestFullSpan Γ Λ :=
    native_guest_depth81_eq_full Γ Λ v₀ hD h0 hRank
  let boundedRank (S : Submodule (actualHostField Γ) CoverMatrix) : Prop :=
    letI : Module (actualHostField Γ) S := Submodule.module S
    FiniteDimensional (actualHostField Γ) S ∧ finrank (actualHostField Γ) S ≤ 81
  have hFullRank : boundedRank (actualGuestFullSpan Γ Λ) := by
    rw [← he]
    exact ⟨hFinite, hRank⟩
  refine ⟨hFullRank.1, hFullRank.2, ?_⟩
  let L : CoverMatrix →ₗ[actualHostField Γ] ℝ :=
    (realNativeScalarLinear u' (t • v₀)).restrictScalars (actualHostField Γ)
  let U := actualHostScalarImage Γ u v
  have hW : nativeGuestWordSpan Γ Λ v₀ D 81 ≤ Submodule.comap L U := by
    apply Submodule.span_le.2
    rintro _ ⟨g, hg, rfl⟩
    have hg85 : g ∈ wordBall (alphabet Λ v₀ D) 85 := by
      obtain ⟨w, hw, hn, hprod⟩ := hg
      exact ⟨w, hw, hn.trans (by decide), hprod⟩
    exact translated_guest_word_scalar_in_actual_host_image Γ Λ u v u' v₀
      (alphabet Λ v₀ D) t hPatch g hg85
  have hFull : actualGuestFullSpan Γ Λ ≤ Submodule.comap L U := he ▸ hW
  intro Y
  exact hFull Y.property

theorem original_guest_F_linear_matrix_readout
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (t : Λ)
    (hInj : Function.Injective (actualHostScalar Γ u v))
    (hPatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v)) :
    ∃ T : actualGuestFullSpan Γ Λ →ₗ[actualHostField Γ] HostCoverMatrix Γ,
      (∀ Y : actualGuestFullSpan Γ Λ,
        actualHostScalar Γ u v (T Y) = coverScalar u' (t • v₀) Y.val) ∧
      (∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
        ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
          T (actualGuestDeckInSpan Γ Λ g) = hostDeckMatrixOverField Γ a) := by
  have hInto := (original_guest_all_readouts_in_host_image Γ Λ u v u' v₀ hD h0 t hPatch).2.2
  have hh : Function.Injective (actualHostScalarLinear Γ u v) := by
    intro X Y h
    apply hInj
    simpa only [actual_host_scalar_linear_read] using h
  let e : HostCoverMatrix Γ ≃ₗ[actualHostField Γ] actualHostScalarImage Γ u v :=
    LinearEquiv.ofInjective (actualHostScalarLinear Γ u v) hh
  let L₀ : actualGuestFullSpan Γ Λ →ₗ[actualHostField Γ] ℝ :=
    ((realNativeScalarLinear u' (t • v₀)).restrictScalars (actualHostField Γ)).comp
      (actualGuestFullSpan Γ Λ).subtype
  let L : actualGuestFullSpan Γ Λ →ₗ[actualHostField Γ] actualHostScalarImage Γ u v := {
    toFun Y := ⟨L₀ Y, hInto Y⟩
    map_add' X Y := by
      apply Subtype.ext
      exact L₀.map_add X Y
    map_smul' s Y := by
      apply Subtype.ext
      exact L₀.map_smul s Y }
  let T := e.symm.toLinearMap.comp L
  have hT (Y : actualGuestFullSpan Γ Λ) :
      actualHostScalar Γ u v (T Y) = coverScalar u' (t • v₀) Y.val := by
    have hEq := congrArg (fun z : actualHostScalarImage Γ u v => z.val) (e.apply_symm_apply (L Y))
    change actualHostScalarLinear Γ u v (T Y) = coverScalar u' (t • v₀) Y.val at hEq
    simpa only [actual_host_scalar_linear_read] using hEq
  refine ⟨T, hT, ?_⟩
  intro g hg
  obtain ⟨a, ha⟩ := hPatch g hg
  refine ⟨a, ha, hInj ?_⟩
  rw [hT]
  have hReal : actualHostMatrixReal Γ (hostDeckMatrixOverField Γ a) =
      actualDeckMatrix (a : PGL(2, ℝ)) := by
    apply Matrix.ext
    intro i j
    rfl
  change coverScalar u' (t • v₀) (actualDeckMatrix (g : PGL(2, ℝ))) =
    coverScalar u v (actualHostMatrixReal Γ (hostDeckMatrixOverField Γ a))
  rw [hReal, actual_deck_calibrated_scalar, actual_deck_calibrated_scalar]
  have hGuest : (g * t) • v₀ = (g : PGL(2, ℝ)) • (t • v₀) := calc
    _ = g • (t • v₀) := mul_smul g t v₀
    _ = _ := rfl
  have hHost : a • v = (a : PGL(2, ℝ)) • v := rfl
  exact congrArg Real.cosh ((congrArg (dist u') hGuest).symm.trans
    (ha.trans (congrArg (dist u) hHost)))

end
end C179Cover
