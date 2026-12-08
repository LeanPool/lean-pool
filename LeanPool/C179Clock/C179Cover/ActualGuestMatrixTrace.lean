/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestFiniteAlgebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.Tower

/-! Appendix E: Actual Guest Matrix Trace. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set Module
open scoped MatrixGroups UpperHalfPlane
noncomputable section

local notation "L" => AlgebraicClosure ℝ

private theorem ordinary_real_matrix_trace_integral
    (F : Type*) [Field F] [Algebra F ℝ]
    (Y : Matrix (Fin 3) (Fin 3) ℝ) (hY : IsIntegral F Y) :
    IsIntegral F (Matrix.trace Y) := by
  obtain ⟨p, hMonic, hp⟩ := hY
  let j : ℝ →ₐ[F] L := IsScalarTower.toAlgHom F ℝ L
  let ι : Matrix (Fin 3) (Fin 3) ℝ →ₐ[F] Matrix (Fin 3) (Fin 3) L :=
    j.mapMatrix
  let YL : Matrix (Fin 3) (Fin 3) L := ι Y
  let q : Polynomial L := p.map (algebraMap F L)
  have hP : Polynomial.aeval YL p = 0 := by
    change Polynomial.aeval (ι Y) p = 0
    change Polynomial.aeval Y p = 0 at hp
    rw [Polynomial.aeval_algHom_apply, hp, map_zero]
  have hq : Polynomial.aeval YL q = 0 :=
    (Polynomial.aeval_map_algebraMap L YL p).trans hP
  have hIntTrace : IsIntegral F (Matrix.trace YL) := by
    rw [Matrix.trace_eq_sum_roots_charpoly YL]
    refine IsIntegral.multiset_sum ?_
    intro z hz
    have hs : z ∈ spectrum L YL :=
      (Matrix.mem_spectrum_iff_isRoot_charpoly (A := YL)).2
        (Polynomial.isRoot_of_mem_roots hz)
    have hzVal : Polynomial.eval z q ∈ spectrum L (Polynomial.aeval YL q) :=
      spectrum.subset_polynomial_aeval YL q ⟨z, hs, rfl⟩
    rw [hq, spectrum.zero_eq] at hzVal
    have hz0 : Polynomial.eval z q = 0 := Set.mem_singleton_iff.mp hzVal
    refine ⟨p, hMonic, ?_⟩
    have hzAeval : Polynomial.aeval z q = 0 :=
      (congrFun (Polynomial.coe_aeval_eq_eval z) q).trans hz0
    exact (Polynomial.aeval_map_algebraMap L z p).symm.trans hzAeval
  have hτ : j (Matrix.trace Y) = Matrix.trace YL :=
    AddMonoidHom.map_trace j.toAddMonoidHom Y
  rw [← hτ] at hIntTrace
  exact (isIntegral_algHom_iff j j.injective).mp hIntTrace

theorem actual_guest_matrix_trace_mem_host_field (Γ Λ : Subgroup PGL(2, ℝ))
    (hFinite : FiniteDimensional (actualHostField Γ) (actualGuestFullSpan Γ Λ))
    (Y : CoverMatrix) (hY : Y ∈ actualGuestFullSpan Γ Λ) :
    Matrix.trace Y ∈ actualHostField Γ :=
  actual_host_field_relatively_closed Γ _
    (ordinary_real_matrix_trace_integral (actualHostField Γ) Y
      (actual_guest_matrix_integral Γ Λ hFinite Y hY)).isAlgebraic

end
end C179Cover
