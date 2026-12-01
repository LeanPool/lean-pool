/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundarySpectralAligned
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Extremal spectral coordinates for the boundary model

An eigenbasis permutation places a prescribed helper's two spectral extrema in the aligned slice.
-/

@[expose] public section

noncomputable section
open Matrix Unitary Equiv Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.BoundaryReindex
variable {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
private theorem two_point_perm (a b i j : k) (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm k, σ a = i ∧ σ b = j := by
  classical
  let p := Equiv.swap a i
  let q := Equiv.swap (p b) j
  refine ⟨p.trans q, ?_, ?_⟩
  · have hp : p a = i := Equiv.swap_apply_left a i
    have hpb : p b ≠ i := by
      intro h
      apply hab
      apply p.injective
      rw [h, hp]
    simp only [Equiv.trans_apply, hp]
    exact Equiv.swap_apply_of_ne_of_ne hpb.symm hij
  · simp only [Equiv.trans_apply]
    exact Equiv.swap_apply_left (p b) j

omit [Fintype k] [DecidableEq k] in
private theorem extreme_distinct [Finite k] (ell : (Fin 2 ⊕ k) → ℝ) :
    ∃ i j : Fin 2 ⊕ k, i ≠ j ∧
      (∀ z, ell i ≤ ell z) ∧ (∀ z, ell z ≤ ell j) := by
  classical
  let _ := Fintype.ofFinite k
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ ell Finset.univ_nonempty
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ ell Finset.univ_nonempty
  by_cases hij : i = j
  · subst j
    have hconst (z : Fin 2 ⊕ k) : ell z = ell i :=
      le_antisymm (hmax z (Finset.mem_univ z)) (hmin z (Finset.mem_univ z))
    refine ⟨.inl 0,.inl 1, by simp, ?_, ?_⟩
    · intro z
      rw [hconst (.inl 0),hconst z]
    · intro z
      rw [hconst (.inl 1),hconst z]
  · exact ⟨i,j,hij,fun z => hmin z (Finset.mem_univ z),
      fun z => hmax z (Finset.mem_univ z)⟩

private def permUnitary (σ : Equiv.Perm k) : unitary (Matrix k k ℂ) :=
  ⟨σ.permMatrix ℂ, by
    rw [Unitary.mem_iff]
    constructor
    · rw [star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
      rw [← Matrix.permMatrix_mul]
      simp
    · rw [star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
      rw [← Matrix.permMatrix_mul]
      simp⟩

private theorem perm_diagonal (σ : Equiv.Perm k) (ell : k → ℝ) :
    conjStarAlgAut ℂ _ (permUnitary σ)
      (Matrix.diagonal (fun a : k => (ell a : ℂ))) =
      Matrix.diagonal (fun a : k => (ell (σ a) : ℂ)) := by
  rw [Unitary.conjStarAlgAut_apply]
  ext a b
  simp [permUnitary, Matrix.mul_apply, Matrix.diagonal_apply, Equiv.Perm.permMatrix]
  split_ifs with hab <;> simp [hab]


open C149.PhysicalHS C149.BoundaryComplement C149.BoundaryComplementTransport
open C003B.QuantumEntropy

variable {r : Type*} [Fintype r] [DecidableEq r]
local notation "K" => C149.BoundaryComplement.H r

/-- A normalized spectral decomposition retaining the indices of both extrema. -/
theorem ordered_spectral_decomposition_with_extrema (τ : Matrix K K ℂ) (hτ : τ.PosDef)
    (hτt : (trace τ).re = 1) :
    ∃ m M t u v : ℝ, ∃ E : Matrix r r ℂ,
      ∃ U : unitary (Matrix K K ℂ),
      0 < m ∧ m ≤ M ∧ t=M+m ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧
      u^2+v^2=1 ∧ t*u^2=M ∧ t*v^2=m ∧
      E.PosDef ∧ (trace (marginal t u v E)).re=1 ∧
      τ=rotate U (marginal t u v E) ∧
      (∃ i, m = hτ.isHermitian.eigenvalues i) ∧
      (∃ j, M = hτ.isHermitian.eigenvalues j) ∧
      (∀ z, m ≤ hτ.isHermitian.eigenvalues z) ∧
      (∀ z, hτ.isHermitian.eigenvalues z ≤ M) := by
  let ell := hτ.isHermitian.eigenvalues
  obtain ⟨im,iM,hij,hmin,hmax⟩ := extreme_distinct (k:=r) ell
  let m := ell im
  let M := ell iM
  have hm : 0 < m := hτ.eigenvalues_pos im
  have hM : 0 < M := hτ.eigenvalues_pos iM
  have hmM : m ≤ M := hmin iM
  have hab : (Sum.inl (0 : Fin 2) : K) ≠ .inl 1 := by simp
  obtain ⟨σ,hσM,hσm⟩ := two_point_perm (.inl 0 : K) (.inl 1) iM im hab hij.symm
  let P := permUnitary σ
  let U₀ := hτ.isHermitian.eigenvectorUnitary
  let U := U₀ * star P
  let ell' : K → ℝ := ell ∘ σ
  let t := M+m
  let u := Real.sqrt (M/t)
  let v := Real.sqrt (m/t)
  let E := Matrix.diagonal (fun i : r => (ell' (.inr i) : ℂ))
  obtain ⟨ht,hu,hv,hs,htu,htv⟩ :=
    C149.BoundarySpectralAligned.normalized_extremes M m hM hm
  have hE : E.PosDef := by
    apply Matrix.PosDef.diagonal
    intro z
    simpa [E,ell'] using hτ.eigenvalues_pos (σ (.inr z))
  have hdiag : Matrix.diagonal (fun i : K => (ell' i : ℂ)) =
      marginal t u v E :=
    C149.BoundarySpectralAligned.diagonal_blocks ell' t u v
      (by simpa [ell',hσM,M,m,t,u,v] using htu.symm)
      (by simpa [ell',hσm,M,m,t,u,v] using htv.symm)
  have hspec : τ=rotate U (marginal t u v E) := by
    rw [rotate, ← hdiag]
    change τ = conjStarAlgAut ℂ _ (U₀ * star P)
      (Matrix.diagonal (fun i : K => (ell' i : ℂ)))
    rw [conjStarAlgAut_mul_apply]
    have hperm := perm_diagonal σ ell
    have hrev : conjStarAlgAut ℂ _ (star P)
        (Matrix.diagonal (fun i : K => (ell' i : ℂ))) =
        Matrix.diagonal (fun i : K => (ell i : ℂ)) := by
      calc
        conjStarAlgAut ℂ _ (star P)
            (Matrix.diagonal (fun i : K => (ell' i : ℂ))) =
          conjStarAlgAut ℂ _ (star P)
            (conjStarAlgAut ℂ _ P (Matrix.diagonal (fun i : K => (ell i : ℂ)))) := by
              exact congrArg (conjStarAlgAut ℂ _ (star P)) hperm.symm
        _ = conjStarAlgAut ℂ _ (star P * P)
              (Matrix.diagonal (fun i : K => (ell i : ℂ))) := by
              exact (conjStarAlgAut_mul_apply (star P) P _).symm
        _ = Matrix.diagonal (fun i : K => (ell i : ℂ)) := by simp
    rw [hrev]
    exact hτ.isHermitian.spectral_theorem
  have htrace : (trace (marginal t u v E)).re=1 := by
    have hU : star (U : Matrix K K ℂ) * U=1 := coe_star_mul_self U
    rw [hspec,rotate,conjStarAlgAut_apply,Matrix.trace_mul_cycle,hU,
      Matrix.one_mul] at hτt
    exact hτt
  exact ⟨m,M,t,u,v,E,U,hm,hmM,rfl,ht,hu,hv,hs,htu,htv,hE,htrace,
    hspec,⟨im,rfl⟩,⟨iM,rfl⟩,hmin,hmax⟩



theorem ordered_spectral_decomposition (τ : Matrix K K ℂ) (hτ : τ.PosDef)
    (hτt : (trace τ).re = 1) :
    ∃ m M t u v : ℝ, ∃ E : Matrix r r ℂ,
      ∃ U : unitary (Matrix K K ℂ),
      0 < m ∧ m ≤ M ∧ t=M+m ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧
      u^2+v^2=1 ∧ t*u^2=M ∧ t*v^2=m ∧
      E.PosDef ∧ (trace (marginal t u v E)).re=1 ∧
      τ=rotate U (marginal t u v E) ∧
      (∀ z, m ≤ hτ.isHermitian.eigenvalues z) ∧
      (∀ z, hτ.isHermitian.eigenvalues z ≤ M) := by
  obtain ⟨m,M,t,u,v,E,U,hm,hmM,htEq,ht,hu,hv,hs,htu,htv,hE,htrace,hspec,
    _,_,hmin,hmax⟩ := ordered_spectral_decomposition_with_extrema τ hτ hτt
  exact ⟨m,M,t,u,v,E,U,hm,hmM,htEq,ht,hu,hv,hs,htu,htv,hE,htrace,hspec,hmin,hmax⟩

theorem ordered_spectral_decomposition_attained (τ : Matrix K K ℂ) (hτ : τ.PosDef)
    (hτt : (trace τ).re = 1) :
    ∃ m M t u v : ℝ, ∃ E : Matrix r r ℂ,
      ∃ U : unitary (Matrix K K ℂ),
      ∃ im iM : K, m = hτ.isHermitian.eigenvalues im ∧
      M = hτ.isHermitian.eigenvalues iM ∧
      0 < m ∧ m ≤ M ∧ t=M+m ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧
      u^2+v^2=1 ∧ t*u^2=M ∧ t*v^2=m ∧
      E.PosDef ∧ (trace (marginal t u v E)).re=1 ∧
      τ=rotate U (marginal t u v E) ∧
      (∀ z, m ≤ hτ.isHermitian.eigenvalues z) ∧
      (∀ z, hτ.isHermitian.eigenvalues z ≤ M) := by
  obtain ⟨m,M,t,u,v,E,U,hm,hmM,htEq,ht,hu,hv,hs,htu,htv,hE,htrace,hspec,
    ⟨im,him⟩,⟨iM,hiM⟩,hmin,hmax⟩ :=
    ordered_spectral_decomposition_with_extrema τ hτ hτt
  exact ⟨m,M,t,u,v,E,U,im,iM,him,hiM,hm,hmM,htEq,ht,hu,hv,hs,htu,htv,hE,htrace,
    hspec,hmin,hmax⟩



private theorem ratio_extremes (m M t u v c : ℝ)
    (hm : 0 < m) (ht : 0 < t) (htEq : t = M + m)
    (htu : t * u ^ 2 = M) (htv : t * v ^ 2 = m) :
    (1-c^2)/(1-c^2*(v^2-u^2)^2) =
      (1-c^2)/(1-c^2*((M/m-1)/(M/m+1))^2) := by
  have hdiff : v^2-u^2 = (m-M)/(M+m) := by
    rw [← htEq]
    apply (eq_div_iff (ne_of_gt ht)).2
    nlinarith [htu,htv]
  have hk : (M/m-1)/(M/m+1) = (M-m)/(M+m) := by
    have hne : M+m ≠ 0 := by rw [← htEq]; exact ne_of_gt ht
    field_simp
  rw [hdiff,hk]
  congr 1
  ring


private def mix {n : Type*}
    (ε : ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (1-ε) • A+ε • B

/-- Source DRE23 Section 3: for every prescribed faithful trace-one helper
of dimension at least two, actual finite-dimensional fixed endpoints and a
faithful common regularizer attain the extreme-eigenvalue boundary b_K. -/
theorem prescribed_extreme_ratio (τ : Matrix K K ℂ) (hτ : τ.PosDef)
    (hτt : (trace τ).re = 1) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ m M t u v : ℝ, ∃ E : Matrix r r ℂ,
      ∃ U : unitary (Matrix K K ℂ),
      0 < m ∧ m ≤ M ∧ t=M+m ∧
      (∀ z, m ≤ hτ.isHermitian.eigenvalues z) ∧
      (∀ z, hτ.isHermitian.eigenvalues z ≤ M) ∧
      (let A := rotate U (upperBlock t u v E)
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
         (𝓝 ((1-c^2)/(1-c^2*((M/m-1)/(M/m+1))^2)))) := by
  obtain ⟨m,M,t,u,v,E,U,hm,hmM,htEq,ht,hu,hv,hs,htu,htv,hE,htrace,
    hspec,hmin,hmax⟩ := ordered_spectral_decomposition τ hτ hτt
  refine ⟨m,M,t,u,v,E,U,hm,hmM,htEq,hmin,hmax,?_⟩
  let A := rotate U (upperBlock t u v E)
  let B := rotate U (lowerBlock t u v E)
  let C := rotate U (signalBlock t u v E)
  let R := reference C C
  let S := reference A B
  let Z := cqVectors (k:=K) c
  have h := rotated_direct_sum_ratio U c t u v hc hc1 ht hu hv hs E hE htrace
  rcases h with ⟨hA,hB,hC,hAB,hCC,_,hratio⟩
  refine ⟨hA,hB,hC,hAB.trans hspec.symm,hCC.trans hspec.symm,?_⟩
  rw [← ratio_extremes m M t u v c hm ht htEq htu htv]
  exact hratio

end C149.BoundaryReindex
