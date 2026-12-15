/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundaryComplementTransport

/-!
# Spectral coordinates for the boundary model

Two selected eigenvalues and their complement give a direct-sum representation of a faithful helper.
-/

@[expose] public section

noncomputable section
open Matrix Unitary Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.BoundarySpectralAligned
open C149.PhysicalHS C149.BoundaryComplement C149.BoundaryComplementTransport
open C003B.QuantumEntropy

variable {r : Type*} [Fintype r] [DecidableEq r]
local notation "K" => C149.BoundaryComplement.H r

private def mix {n : Type*}
    (ε : ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (1-ε) • A+ε • B

omit [Fintype r] in
theorem diagonal_blocks (ell : K → ℝ) (t u v : ℝ)
    (h0 : ell (.inl 0) = t * u ^ 2) (h1 : ell (.inl 1) = t * v ^ 2) :
    Matrix.diagonal (fun i : K => (ell i : ℂ)) =
      marginal t u v (Matrix.diagonal (fun i : r => (ell (.inr i) : ℂ))) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal, marginal, C149.BoundarySharpness.marginal,
          h0, h1, Complex.real_smul]
    | inr j => simp [Matrix.diagonal, marginal]
  | inr i =>
    cases j with
    | inl j => simp [Matrix.diagonal, marginal]
    | inr j => simp [Matrix.diagonal, marginal]

theorem normalized_extremes (M m : ℝ) (hM : 0 < M) (hm : 0 < m) :
    let t := M+m
    let u := Real.sqrt (M/t)
    let v := Real.sqrt (m/t)
    0 < t ∧ 0 < u ∧ 0 < v ∧ u^2+v^2=1 ∧ t*u^2=M ∧ t*v^2=m := by
  dsimp
  have ht : 0 < M+m := add_pos hM hm
  have hMt : 0 < M/(M+m) := div_pos hM ht
  have hmt : 0 < m/(M+m) := div_pos hm ht
  have hu2 : (Real.sqrt (M/(M+m)))^2 = M/(M+m) := Real.sq_sqrt hMt.le
  have hv2 : (Real.sqrt (m/(M+m)))^2 = m/(M+m) := Real.sq_sqrt hmt.le
  refine ⟨ht, Real.sqrt_pos.2 hMt, Real.sqrt_pos.2 hmt, ?_, ?_, ?_⟩
  · rw [hu2,hv2]
    field_simp
  · rw [hu2]
    field_simp
  · rw [hv2]
    field_simp


/-- The spectral coordinates of any prescribed faithful helper form a genuine
two-eigenspace slice plus positive complement. The selected coordinates can
be any two positive spectral coordinates; extremality is a separate selection. -/
theorem spectral_aligned (τ : Matrix K K ℂ) (hτ : τ.PosDef)
    (hτt : (trace τ).re = 1) :
    let ell := hτ.isHermitian.eigenvalues
    let M := ell (.inl 0)
    let m := ell (.inl 1)
    let t := M+m
    let u := Real.sqrt (M/t)
    let v := Real.sqrt (m/t)
    let E := Matrix.diagonal (fun i : r => (ell (.inr i) : ℂ))
    let U := hτ.isHermitian.eigenvectorUnitary
    0 < t ∧ 0 < u ∧ 0 < v ∧ u^2+v^2=1 ∧ E.PosDef ∧
      (trace (marginal t u v E)).re=1 ∧
      τ=rotate U (marginal t u v E) ∧ t*u^2=M ∧ t*v^2=m := by
  dsimp
  let ell := hτ.isHermitian.eigenvalues
  let M := ell (.inl 0)
  let m := ell (.inl 1)
  let t := M+m
  let u := Real.sqrt (M/t)
  let v := Real.sqrt (m/t)
  let E := Matrix.diagonal (fun i : r => (ell (.inr i) : ℂ))
  let U := hτ.isHermitian.eigenvectorUnitary
  have hM : 0 < M := hτ.eigenvalues_pos (.inl 0)
  have hm : 0 < m := hτ.eigenvalues_pos (.inl 1)
  obtain ⟨ht,hu,hv,hs,htu,htv⟩ := normalized_extremes M m hM hm
  have hE : E.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    simpa [E,ell] using hτ.eigenvalues_pos (.inr i)
  have hdiag : Matrix.diagonal (fun i : K => (ell i : ℂ)) =
      marginal t u v E := diagonal_blocks ell t u v
        (by simpa [M,m,t,u,v] using htu.symm)
        (by simpa [M,m,t,u,v] using htv.symm)
  have hspec : τ=rotate U (marginal t u v E) := by
    rw [rotate, ← hdiag]
    exact hτ.isHermitian.spectral_theorem
  have htrace : (trace (marginal t u v E)).re=1 := by
    have hU : (U : Matrix K K ℂ)ᴴ * U=1 := coe_star_mul_self U
    rw [hspec,rotate,conjStarAlgAut_apply,Matrix.trace_mul_cycle,
      show star (U : Matrix K K ℂ) * U=1 from by simpa [star_eq_conjTranspose] using hU,
      Matrix.one_mul] at hτt
    exact hτt
  exact ⟨ht,hu,hv,hs,hE,htrace,hspec,htu,htv⟩


/-- For every prescribed faithful marginal on a fixed higher-dimensional
helper, the two displayed spectral coordinates furnish an actual sharp
fixed-endpoint CFC ratio at their own pairwise condition number. -/
theorem prescribed_pair_ratio (τ : Matrix K K ℂ) (hτ : τ.PosDef)
    (hτt : (trace τ).re = 1) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    let ell := hτ.isHermitian.eigenvalues
    let M := ell (.inl 0)
    let m := ell (.inl 1)
    let t := M+m
    let u := Real.sqrt (M/t)
    let v := Real.sqrt (m/t)
    let E := Matrix.diagonal (fun i : r => (ell (.inr i) : ℂ))
    let U := hτ.isHermitian.eigenvectorUnitary
    let A := rotate U (upperBlock t u v E)
    let B := rotate U (lowerBlock t u v E)
    let C := rotate U (signalBlock t u v E)
    let R := reference C C
    let S := reference A B
    let Z := cqVectors (k:=K) c
    A.PosSemidef ∧ B.PosSemidef ∧ C.PosDef ∧
    A+B=τ ∧ C+C=τ ∧
    Tendsto (fun ε : ℝ =>
      quantumRelEntropy (mix ε (Z*R*Zᴴ) (Z*R*Zᴴ))
        (mix ε (Z*S*Zᴴ) (Z*R*Zᴴ)) /
      quantumRelEntropy (mix ε R R) (mix ε S R))
      (𝓝[Set.Ioi 0] 0)
      (𝓝 ((1-c^2)/(1-c^2*(v^2-u^2)^2))) := by
  dsimp
  let ell := hτ.isHermitian.eigenvalues
  let M := ell (.inl 0)
  let m := ell (.inl 1)
  let t := M+m
  let u := Real.sqrt (M/t)
  let v := Real.sqrt (m/t)
  let E := Matrix.diagonal (fun i : r => (ell (.inr i) : ℂ))
  let U := hτ.isHermitian.eigenvectorUnitary
  obtain ⟨ht,hu,hv,hs,hE,htrace,hspec,_,_⟩ := spectral_aligned τ hτ hτt
  have h := rotated_direct_sum_ratio U c t u v hc hc1 ht hu hv hs E hE htrace
  rcases h with ⟨hA,hB,hC,hAB,hCC,_,hratio⟩
  refine ⟨hA,hB,hC,?_,?_,hratio⟩
  · exact hAB.trans hspec.symm
  · exact hCC.trans hspec.symm


end C149.BoundarySpectralAligned
