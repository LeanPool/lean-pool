/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CommutatorDiamond

/-! Norm calculus for the genuine real diamond supremum, with boundedness
made explicit. Every estimate is derived from the genuine all-matrix trace
norm; no non-CP norm property is assumed. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem diamondNorm_nonneg (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hb : BddAbove (diamondValues T)) : 0 ≤ diamondNorm T :=
  le_csSup hb (zero_mem_diamondValues T)

lemma diamondValues_add_bddAbove (F G : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hF : BddAbove (diamondValues F)) (hG : BddAbove (diamondValues G)) :
    BddAbove (diamondValues (F + G)) := by
  refine ⟨diamondNorm F + diamondNorm G, ?_⟩
  rintro r ⟨m,X,hX,rfl⟩
  rw [matrixAmplification_add]
  exact (norm_add_le_all_matrices _ _).trans (add_le_add
    (le_csSup hF ⟨m,X,hX,rfl⟩) (le_csSup hG ⟨m,X,hX,rfl⟩))

theorem diamondNorm_add_le (F G : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hF : BddAbove (diamondValues F)) (hG : BddAbove (diamondValues G)) :
    diamondNorm (F + G) ≤ diamondNorm F + diamondNorm G := by
  apply csSup_le ⟨0,zero_mem_diamondValues _⟩
  rintro r ⟨m,X,hX,rfl⟩
  rw [matrixAmplification_add]
  exact (norm_add_le_all_matrices _ _).trans (add_le_add
    (le_csSup hF ⟨m,X,hX,rfl⟩) (le_csSup hG ⟨m,X,hX,rfl⟩))

lemma diamondValues_smul_bddAbove (z : ℂ) (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hF : BddAbove (diamondValues F)) : BddAbove (diamondValues (z • F)) := by
  refine ⟨‖z‖ * diamondNorm F, ?_⟩
  rintro r ⟨m,X,hX,rfl⟩
  rw [matrixAmplification_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (le_csSup hF ⟨m,X,hX,rfl⟩) (_root_.norm_nonneg z)

theorem diamondNorm_smul (z : ℂ) (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hF : BddAbove (diamondValues F)) : diamondNorm (z • F) = ‖z‖ * diamondNorm F := by
  have hb := diamondValues_smul_bddAbove z F hF
  have hup : diamondNorm (z • F) ≤ ‖z‖ * diamondNorm F := by
    apply csSup_le ⟨0,zero_mem_diamondValues _⟩
    rintro r ⟨m,X,hX,rfl⟩
    rw [matrixAmplification_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (le_csSup hF ⟨m,X,hX,rfl⟩) (_root_.norm_nonneg z)
  apply le_antisymm hup
  by_cases hz : z = 0
  · simpa [hz] using diamondNorm_nonneg (z • F) hb
  have hpos : 0 < ‖z‖ := _root_.norm_pos_iff.mpr hz
  have hdiv : diamondNorm F ≤ diamondNorm (z • F) / ‖z‖ := by
    apply csSup_le ⟨0,zero_mem_diamondValues _⟩
    rintro r ⟨m,X,hX,rfl⟩
    apply (le_div_iff₀ hpos).mpr
    have he : ‖z‖ * norm (C113.matrixAmplification F X) ≤ diamondNorm (z • F) := by
      have hh : norm (C113.matrixAmplification (z • F) X) ≤ diamondNorm (z • F) :=
        le_csSup hb ⟨m,X,hX,rfl⟩
      rwa [matrixAmplification_smul,norm_smul] at hh
    simpa [mul_comm] using he
  simpa [mul_comm] using (le_div_iff₀ hpos).mp hdiv

lemma diamondValues_sub_bddAbove (F G : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hF : BddAbove (diamondValues F)) (hG : BddAbove (diamondValues G)) :
    BddAbove (diamondValues (F - G)) := by
  have hg : BddAbove (diamondValues ((-1 : ℂ) • G)) := diamondValues_smul_bddAbove (-1) G hG
  have he : F - G = F + (-1 : ℂ) • G := by module
  rw [he]
  exact diamondValues_add_bddAbove F ((-1 : ℂ) • G) hF hg

theorem diamondNorm_sub_le (F G : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hF : BddAbove (diamondValues F)) (hG : BddAbove (diamondValues G)) :
    diamondNorm (F - G) ≤ diamondNorm F + diamondNorm G := by
  have hg : BddAbove (diamondValues ((-1 : ℂ) • G)) := diamondValues_smul_bddAbove (-1) G hG
  have h := diamondNorm_add_le F ((-1 : ℂ) • G) hF hg
  rw [diamondNorm_smul (-1) G hG] at h
  have he : F - G = F + (-1 : ℂ) • G := by module
  rw [he]
  simpa using h

theorem diamondNorm_reverse_triangle (F G : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hF : BddAbove (diamondValues F)) (hG : BddAbove (diamondValues G)) :
    diamondNorm F - diamondNorm G ≤ diamondNorm (F - G) := by
  have h := diamondNorm_add_le (F - G) G (diamondValues_sub_bddAbove F G hF hG) hG
  rw [sub_add_cancel] at h
  linarith

end C113.SchattenOne
