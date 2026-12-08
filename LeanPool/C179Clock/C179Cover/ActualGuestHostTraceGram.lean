/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestRealFullSpan
public import LeanPool.C179Clock.C179Cover.ActualGuestMatrixTrace
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-! Appendix E: Actual Guest Host Trace Gram. -/

@[expose] public section
namespace C179Cover

open Matrix Set UpperHalfPlane Module A62U5.Deck
open scoped MatrixGroups UpperHalfPlane BigOperators
noncomputable section

theorem actual_guest_real_basis_from_original_deck
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) :
    ∃ B : Basis (Fin 9) ℝ CoverMatrix,
      ∀ i : Fin 9, ∃ g : Λ, actualDeckMatrix (g : PGL(2, ℝ)) = B i := by
  classical
  let S : Set CoverMatrix := Set.range (fun g : Λ => actualDeckMatrix (g : PGL(2, ℝ)))
  have hS : (⊤ : Submodule ℝ CoverMatrix) ≤ Submodule.span ℝ S :=
    (original_guest_real_deck_matrix_span_eq_top Λ hD).ge
  let I : Set CoverMatrix := (linearIndepOn_empty ℝ id).extend (Set.empty_subset S)
  let B : Basis I ℝ CoverMatrix := Basis.ofSpan hS
  let _ : Fintype I := FiniteDimensional.fintypeBasisIndex B
  have hCard : Fintype.card I = Fintype.card (Fin 9) := by
    rw [← Module.finrank_eq_card_basis B]
    norm_num [CoverMatrix, Module.finrank_matrix]
  let e : I ≃ Fin 9 := Fintype.equivOfCardEq hCard
  refine ⟨B.reindex e, ?_⟩
  intro i
  rw [Basis.reindex_apply]
  have hm : B (e.symm i) ∈ S := Basis.ofSpan_subset hS ⟨e.symm i, rfl⟩
  exact hm

/-- The matrix of real trace pairings of the chosen deck basis. -/
def actualGuestRealTraceGram (B : Basis (Fin 9) ℝ CoverMatrix) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of (fun i j => Matrix.trace (B j * B i))

private def actualTraceRight (X : CoverMatrix) : CoverMatrix →ₗ[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin 3) ℝ ℝ).comp (LinearMap.mulRight ℝ X)

private def actualTraceLeft (X : CoverMatrix) : CoverMatrix →ₗ[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin 3) ℝ ℝ).comp (LinearMap.mulLeft ℝ X)

theorem actual_guest_real_trace_gram_det_ne_zero (B : Basis (Fin 9) ℝ CoverMatrix) :
    (actualGuestRealTraceGram B).det ≠ 0 := by
  classical
  intro hZero
  obtain ⟨c, hc, hKer⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := actualGuestRealTraceGram B)).mpr hZero
  let Y : CoverMatrix := ∑ j : Fin 9, c j • B j
  have hPair (i : Fin 9) : Matrix.trace (Y * B i) = 0 := by
    have hh := congrFun hKer i
    calc
      _ = ∑ j : Fin 9, c j * Matrix.trace (B j * B i) := by
        change actualTraceRight (B i) (∑ j : Fin 9, c j • B j) = _
        simp only [map_sum, map_smul, smul_eq_mul]
        rfl
      _ = ∑ j : Fin 9, Matrix.trace (B j * B i) * c j :=
        Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      _ = 0 := by
        simpa only [Matrix.mulVec_apply_eq_sum, actualGuestRealTraceGram, Matrix.of_apply,
          Pi.zero_apply] using hh
  have hYzero : Y = 0 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro Z
    have hL : actualTraceLeft Y = 0 := by
      apply B.ext
      intro i
      change Matrix.trace (Y * B i) = 0
      exact hPair i
    have h := LinearMap.congr_fun hL Z
    change Matrix.trace (Y * Z) = 0 at h
    simpa only [zero_mul, Matrix.trace_zero] using h
  have he : B.equivFun.symm c = 0 := by
    rw [Basis.equivFun_symm_apply]
    exact hYzero
  exact hc (B.equivFun.symm.injective (he.trans (map_zero _).symm))

theorem actual_guest_deck_product_trace_mem_host
    (Γ Λ : Subgroup PGL(2, ℝ))
    (hFinite : FiniteDimensional (actualHostField Γ) (actualGuestFullSpan Γ Λ)) (g h : Λ) :
    Matrix.trace (actualDeckMatrix (g : PGL(2, ℝ)) * actualDeckMatrix (h : PGL(2, ℝ))) ∈
      actualHostField Γ := by
  have hMem : actualDeckMatrix (g : PGL(2, ℝ)) *
      actualDeckMatrix (h : PGL(2, ℝ)) ∈ actualGuestFullSpan Γ Λ := by
    change actualDeckMatrix (g : PGL(2, ℝ)) * actualDeckMatrix (h : PGL(2, ℝ)) ∈
      Submodule.span (actualHostField Γ)
        (Set.range (fun j : Λ => actualDeckMatrix (j : PGL(2, ℝ))))
    apply Submodule.subset_span
    refine ⟨g * h, ?_⟩
    change actualDeckMatrix ((g * h : Λ) : PGL(2, ℝ)) = _
    rw [Subgroup.coe_mul, actual_deck_mul]
  exact actual_guest_matrix_trace_mem_host_field Γ Λ hFinite _ hMem

/-- The trace-pairing matrix for the chosen deck labels with entries in the actual host field. -/
def actualGuestHostTraceGram
    (Γ Λ : Subgroup PGL(2, ℝ))
    (hFinite : FiniteDimensional (actualHostField Γ) (actualGuestFullSpan Γ Λ))
    (g : Fin 9 → Λ) : Matrix (Fin 9) (Fin 9) (actualHostField Γ) :=
  Matrix.of (fun i j =>
    ⟨Matrix.trace (actualDeckMatrix (g j : PGL(2, ℝ)) * actualDeckMatrix (g i : PGL(2, ℝ))),
      actual_guest_deck_product_trace_mem_host Γ Λ hFinite (g j) (g i)⟩)

theorem actual_guest_host_trace_gram_nonsingular
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D)
    (hFinite : FiniteDimensional (actualHostField Γ) (actualGuestFullSpan Γ Λ)) :
    ∃ (B : Basis (Fin 9) ℝ CoverMatrix) (g : Fin 9 → Λ),
      (∀ i, actualDeckMatrix (g i : PGL(2, ℝ)) = B i) ∧
      (actualGuestHostTraceGram Γ Λ hFinite g).map (algebraMap (actualHostField Γ) ℝ) =
        actualGuestRealTraceGram B ∧
      (actualGuestHostTraceGram Γ Λ hFinite g).det ≠ 0 := by
  classical
  obtain ⟨B, hLabels⟩ := actual_guest_real_basis_from_original_deck Λ hD
  let g (i : Fin 9) := Classical.choose (hLabels i)
  have hg (i : Fin 9) : actualDeckMatrix (g i : PGL(2, ℝ)) = B i :=
    Classical.choose_spec (hLabels i)
  let G := actualGuestHostTraceGram Γ Λ hFinite g
  have hMap : G.map (algebraMap (actualHostField Γ) ℝ) = actualGuestRealTraceGram B := by
    apply Matrix.ext
    intro i j
    change Matrix.trace (actualDeckMatrix (g j : PGL(2, ℝ)) *
      actualDeckMatrix (g i : PGL(2, ℝ))) = Matrix.trace (B j * B i)
    rw [hg j, hg i]
  refine ⟨B, g, hg, hMap, ?_⟩
  intro hZero
  have hGZero : G.det = 0 := hZero
  apply actual_guest_real_trace_gram_det_ne_zero B
  rw [← hMap]
  change ((algebraMap (actualHostField Γ) ℝ).mapMatrix G).det = 0
  rw [← (algebraMap (actualHostField Γ) ℝ).map_det, hGZero, map_zero]

end
end C179Cover
