/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CoordinateChange
public import LeanPool.Gichev.Extension.Quadratic
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Orthogonal diagonalization of a homogeneous quadratic form
-/

@[expose] public section

noncomputable section
namespace Conic
open Finset MvPolynomial
open Niven (Q)

/-- A real square matrix of size three. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

theorem representation {p : Form} (hp : p.IsHomogeneous 2) :
    ∃ M : Mat, M.IsHermitian ∧ ∀ z, eval z p = ∑ i, z i * M.mulVec z i := by
  have hh (i : Fin 3) : (pderiv i p).IsHomogeneous 1 := hp.pderiv
  choose v hv using fun i => linear (hh i)
  let M : Mat := Matrix.of fun i j => (v i j + v j i) / 4
  refine ⟨M, Matrix.IsHermitian.ext (fun i j => by simp [M, add_comm]), ?_⟩
  intro z
  have eq := congrArg (eval z) hp.sum_X_mul_pderiv
  simp only [map_mul, eval_X, hv, lin_eval, Fin.sum_univ_three, two_smul, map_add] at eq
  simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three]
  linear_combination -eq / 2

theorem quadratic_expansion {p : Form} (hp : p.IsHomogeneous 2) :
    ∃ a b c d e f : ℝ, p = Q a b c + (C d * X 0 * X 1 + C e * X 0 * X 2 + C f * X 1 * X 2) := by
  obtain ⟨M, _, h⟩ := representation hp
  refine ⟨M 0 0, M 1 1, M 2 2, M 0 1 + M 1 0, M 0 2 + M 2 0, M 1 2 + M 2 1, ?_⟩
  apply MvPolynomial.funext
  intro z
  rw [h]
  simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem eig_turn {M : Mat} {e : Frame} {d : Vec}
    (h : ∀ j i, (∑ k, M i k * e j k) = d j * e j i) (z : Vec) :
    M.mulVec (turn e z) = turn e (fun j => d j * z j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, turn, mul_sum, ←mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, h]
  apply sum_congr rfl
  intro j _
  ring

theorem diagonalize {p : Form} (hp : p.IsHomogeneous 2) :
    ∃ (e : Frame) (a b c : ℝ), Orthonormal ℝ e ∧ rotate e p = Q a b c := by
  obtain ⟨M, hM, he⟩ := representation hp
  let e : Frame := hM.eigenvectorBasis
  let d : Vec := hM.eigenvalues
  have ho : Orthonormal ℝ e := hM.eigenvectorBasis.orthonormal
  have h (j i) : (∑ k, M i k * e j k) = d j * e j i := by
    have hh := congrFun (hM.mulVec_eigenvectorBasis j) i
    simpa [Matrix.mulVec, dotProduct, e, d] using hh
  refine ⟨e, d 0, d 1, d 2, ho, ?_⟩
  apply MvPolynomial.funext
  intro z
  rw [rotate_eval, he, eig_turn h]
  have hh := adjoint e z (turn e (fun j => d j * z j))
  rw [back_turn ho, lin_eval, lin_eval] at hh
  rw [Fin.sum_univ_three, hh]
  simp [Q]
  ring
end Conic
end
