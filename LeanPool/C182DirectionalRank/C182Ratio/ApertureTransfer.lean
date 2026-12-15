/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Ratio.Normalized
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Aperture Transfer -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function Module ContinuousLinearMap
open scoped Topology InnerProductSpace InnerProduct ComplexConjugate ComplexOrder Matrix
namespace C182Ratio

open U22V C182TriadOp C182Aperture

section Rectangular

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Literal finite-dimensional transfer: the synthesis-adjoint range is
contained in E, so the matched rectangular matrix is a full Gram factor
of both compressions. -/
theorem det_input_eq_output (T : F →L[ℂ] H) (E : Submodule ℂ H)
    (b : OrthonormalBasis I ℂ E) (v : OrthonormalBasis J ℂ F)
    (hs : ∀ x, T x ∈ E) :
    (1 - frameMatrix (fun i => (b i : H)) (T.comp T.adjoint)).det =
      (1 - Matrix.gram ℂ (fun j => T (v j))).det := by
  let M : Matrix I J ℂ := fun i j => ⟪(b i : H),T (v j)⟫_ℂ
  have hT (j : J) : T (v j) ∈ E := hs _
  have hin : M * M.conjTranspose = frameMatrix (fun i => (b i : H)) (T.comp T.adjoint) := by
    ext i j
    change (∑ k, ⟪(b i : H),T (v k)⟫_ℂ * conj ⟪(b j : H),T (v k)⟫_ℂ) =
      ⟪(b i : H),T (T.adjoint (b j : H))⟫_ℂ
    calc
      _ = ∑ k, ⟪T.adjoint (b i : H),v k⟫_ℂ * ⟪v k,T.adjoint (b j : H)⟫_ℂ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← adjoint_inner_left T,← adjoint_inner_left T,inner_conj_symm]
      _ = ⟪T.adjoint (b i : H),T.adjoint (b j : H)⟫_ℂ := v.sum_inner_mul_inner _ _
      _ = _ := adjoint_inner_left T _ _
  have hout : M.conjTranspose * M = Matrix.gram ℂ (fun j => T (v j)) := by
    ext i j
    let xi : E := ⟨T (v i),hT i⟩
    let xj : E := ⟨T (v j),hT j⟩
    change (∑ k, conj ⟪b k,xi⟫_ℂ * ⟪b k,xj⟫_ℂ) = ⟪xi,xj⟫_ℂ
    simp only [inner_conj_symm]
    exact b.sum_inner_mul_inner _ _
  rw [← hin,← hout]
  exact Matrix.det_one_sub_mul_comm M M.conjTranspose

end Rectangular

end C182Ratio
