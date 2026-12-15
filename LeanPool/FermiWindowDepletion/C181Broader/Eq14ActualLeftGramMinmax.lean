/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.C182DirectionalRank.C182Rank.SpectralCount
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # Eq14 Actual Left Gram Minmax -/

public section
noncomputable section
open Set Filter ContinuousLinearMap
open scoped InnerProductSpace

namespace C181Broader

/-- Inclusive spectral deficiency count on the actual left Gram GG*.
Each index is a basis vector, so repeated eigenvalues keep their full count. -/
theorem eq14_left_gram_minmax_defect_count {X Y I : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) (u : HilbertBasis I ℂ Y) (ell : I → ℝ)
    (he : ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i)
    (V : Submodule ℂ Y) (δ : ℝ)
    (hV : ∀ v ∈ V, ‖v‖ ^ 2 - ‖G.adjoint v‖ ^ 2 ≤ δ * ‖v‖ ^ 2) :
    ∃ J : Finset I, J.card = Module.finrank ℂ V ∧ ∀ i ∈ J, 1 - ell i ≤ δ := by
  let B := ContinuousLinearMap.id ℂ Y - G ∘L G.adjoint
  have hSym : B.IsSymmetric := by
    intro v w
    change inner ℂ (v-G (G.adjoint v)) w = inner ℂ v (w-G (G.adjoint w))
    rw [inner_sub_left, inner_sub_right,
      ← G.adjoint_inner_right (G.adjoint v) w, ← G.adjoint_inner_left (G.adjoint w) v]
  have hEig (i : I) : B (u i) = ((1-ell i : ℝ) : ℂ) • u i := by
    change u i - G (G.adjoint (u i)) = _
    rw [he]
    push_cast
    rw [sub_smul, one_smul]
  have hEnergy (v : Y) : (inner ℂ v (B v)).re = ‖v‖ ^ 2 - ‖G.adjoint v‖^2 := by
    have h := G.adjoint.apply_norm_sq_eq_inner_adjoint_right v
    rw [adjoint_adjoint] at h
    change ‖G.adjoint v‖^2 = (inner ℂ v (G (G.adjoint v))).re at h
    change (inner ℂ v (v - G (G.adjoint v))).re = _
    rw [inner_sub_right, Complex.sub_re, ← h]
    have hr : (inner ℂ v v).re = ‖v‖ ^ 2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    rw [hr]
  exact C182Rank.minmax_eigenindex_count u B hSym (fun i => 1-ell i) hEig δ V
    (fun v hv => by
      have h := hV v hv
      change (inner ℂ v (B v)).re ≤ _
      rwa [hEnergy])

private theorem eq14_right_capture_left_image {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) (w : X) (δ : ℝ)
    (h : ‖w‖ ^ 2 - ‖G w‖ ^ 2 ≤ δ * ‖w‖ ^ 2) :
    ‖G w‖^2 - ‖G.adjoint (G w)‖^2 ≤ δ*‖G w‖^2 := by
  by_cases hw : w = 0
  · subst w
    simp
  let A := ‖w‖ ^ 2
  let B := ‖G w‖^2
  let C := ‖G.adjoint (G w)‖^2
  have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hB : 0 ≤ B := sq_nonneg _
  have hCS : B ^ 2 ≤ A * C := by
    have he : B = (inner ℂ w (G.adjoint (G w))).re := G.apply_norm_sq_eq_inner_adjoint_right w
    have hu : B ≤ ‖w‖ * ‖G.adjoint (G w)‖ :=
      he.trans_le ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    simpa only [A, C, mul_pow] using pow_le_pow_left₀ hB hu 2
  have hStart : (1-δ) * A ≤ B := by
    change A - B ≤ δ * A at h
    nlinarith only [h]
  have hMul : ((1-δ) * B) * A ≤ C * A := by
    calc
      ((1-δ) * B) * A = ((1-δ) * A) * B := by ring
      _ ≤ B^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hStart hB
      _ ≤ C * A := hCS.trans_eq (mul_comm A C)
  have hFinal : (1-δ) * B ≤ C := (mul_le_mul_iff_right₀ hA).1 (by simpa only [mul_comm A] using
    hMul)
  change B-C ≤ δ * B
  nlinarith only [hFinal]

/-- A genuine finite-dimensional right trial produces the same-dimensional
left trial via the actual operator, without importing a separately paired
left spectrum. The original GG* min--max gives the deficiency count. -/
theorem eq14_right_trial_to_left_gram_count {M X Y I : Type*}
    [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) (u : HilbertBasis I ℂ Y) (ell : I → ℝ)
    (he : ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i)
    (T : M →ₗ[ℂ] X) (hT : Function.Injective T) {δ : ℝ} (hδ : δ < 1)
    (trial : ∀ w : M, ‖T w‖^2 - ‖G (T w)‖^2 ≤ δ*‖T w‖^2) :
    ∃ J : Finset I, J.card = Module.finrank ℂ M ∧ ∀ i ∈ J, 1 - ell i ≤ δ := by
  let L := G.toLinearMap.comp T
  have hL : Function.Injective L := by
    intro v w h
    have hZero : G (T (v-w)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact h
    have hI := trial (v-w)
    rw [hZero, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hI
    have h0 : T (v-w) = 0 := by
      by_contra hne
      have hp : 0 < ‖T (v-w)‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      exact (not_lt_of_ge hI) (by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hδ hp)
    apply sub_eq_zero.mp
    exact hT (h0.trans T.map_zero.symm)
  have hV : ∀ v ∈ LinearMap.range L, ‖v‖ ^ 2 - ‖G.adjoint v‖^2 ≤ δ*‖v‖ ^ 2 := by
    intro v hv
    obtain ⟨w, rfl⟩ := hv
    exact eq14_right_capture_left_image G (T w) δ (trial w)
  obtain ⟨J, hJ, hErr⟩ := eq14_left_gram_minmax_defect_count G u ell he (LinearMap.range L) δ hV
  exact ⟨J, hJ.trans (LinearEquiv.finrank_eq (LinearEquiv.ofInjective L hL)).symm, hErr⟩

end C181Broader
