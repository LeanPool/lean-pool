/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ActualComparisonRank

/-! Canonical Hermitian eigenvalue formulation of the almost-projective result.
The rank identity counts the fractional eigenvalues with multiplicity. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.ComparisonEigenvalueCount
open C003B.BlockGap C149.DRE43ThresholdSupport C149.AlmostProjectiveEffect
open C149.ComparisonEffects C149.ActualComparisonRank
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The ordinary real eigenvalues in the Hermitian diagonalization of the effect matrix. -/
def effectEigenvalues (E : Matrix H H ℂ) (hE : Effect E) : H → ℝ :=
  hE.1.posSemidef.isHermitian.eigenvalues

/-- Exact ordinary rank identity in any unitary effect diagonalization. -/
theorem rank_sum_eq_card_add_fractional (F : Matrix.unitaryGroup H ℂ) (x : H → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (rateMatrix F x).rank+(1-rateMatrix F x).rank=Fintype.card H+
      (Finset.univ.filter (fun i => 0<x i ∧ x i<1)).card := by
  classical
  rw [rateMatrix_complement,
    rateMatrix_rank_eq_positive_cut F x (fun i => (hx i).1),
    rateMatrix_rank_eq_positive_cut F (fun i => 1-x i) (fun i => sub_nonneg.mpr (hx i).2)]
  let S : Finset H := Finset.univ.filter (fun i => 0<x i)
  let T : Finset H := Finset.univ.filter (fun i => x i<1)
  have hT : rateCut (fun i => 1-x i) 0=T := by
    ext i; simp [rateCut,T,sub_pos]
  change S.card+(rateCut (fun i => 1-x i) 0).card=Fintype.card H+_
  rw [hT]
  have hu : S ∪ T=Finset.univ := by
    ext i
    simp only [S,T,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro _; trivial
    · intro _
      by_cases hi : 0<x i
      · exact Or.inl hi
      · exact Or.inr (by linarith [(hx i).1])
  have hi : S ∩ T=Finset.univ.filter (fun i => 0<x i ∧ x i<1) := by
    ext i; simp [S,T]
  simpa only [hu,hi,Finset.card_univ] using (Finset.card_union_add_card_inter S T).symm

/-- The actual canonical eigenvalues of an effect lie in the closed unit interval. -/
theorem eigenvalues_mem_Icc (E : Matrix H H ℂ) (hE : Effect E) (i : H) :
    0≤effectEigenvalues E hE i ∧
      effectEigenvalues E hE i≤1 := by
  let hH := hE.1.posSemidef.isHermitian
  let F := hH.eigenvectorUnitary
  let x := hH.eigenvalues
  refine ⟨hE.1.posSemidef.eigenvalues_nonneg i,?_⟩
  have hd : (F : Matrix H H ℂ)ᴴ*E*F=diagonal (fun j => (x j:ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply,Function.comp_def,
      star_eq_conjTranspose,RCLike.ofReal_eq_complex_ofReal] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hp := (Matrix.le_iff.mp hE.2).conjTranspose_mul_mul_same (F : Matrix H H ℂ)
  have heq : (F : Matrix H H ℂ)ᴴ*(1-E)*F=1-diagonal (fun j => (x j:ℂ)) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      show (F : Matrix H H ℂ)ᴴ*(F : Matrix H H ℂ)=1 from Unitary.coe_star_mul_self F,hd]
  rw [heq] at hp
  have hh := (Complex.nonneg_iff.mp (hp.diag_nonneg (i:=i))).1
  have hr : 0≤1-x i := by simpa using hh
  change x i≤1
  linarith

/-- A rank-small effect has at most one fractional canonical eigenvalue,
with multiplicity. This is applied below to the constructed optimizer. -/
theorem fractional_eigenvalue_unique (E : Matrix H H ℂ) (hE : Effect E)
    (hrank : E.rank + (1 - E).rank ≤ Fintype.card H + 1) :
    ∀ i j, 0<effectEigenvalues E hE i →
      effectEigenvalues E hE i<1 →
      0<effectEigenvalues E hE j →
      effectEigenvalues E hE j<1 → i=j := by
  classical
  let hH := hE.1.posSemidef.isHermitian
  let F := hH.eigenvectorUnitary
  let x := hH.eigenvalues
  have he : rateMatrix F x=E := by
    simpa only [rateMatrix,Unitary.conjStarAlgAut_apply,Function.comp_def,
      star_eq_conjTranspose,RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem.symm
  have hc := rank_sum_eq_card_add_fractional F x (eigenvalues_mem_Icc E hE)
  rw [he] at hc
  have hcount : (Finset.univ.filter (fun i => 0<x i ∧ x i<1)).card≤1 := by omega
  intro i j hi hi1 hj hj1
  change 0<x i at hi
  change x i<1 at hi1
  change 0<x j at hj
  change x j<1 at hj1
  exact Finset.card_le_one.mp hcount i
    (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using And.intro hi hi1) j
    (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using And.intro hj hj1)

/-- Actual fixed-G maximizer with the canonical-eigenvalue claim stated
explicitly and no assumed primal optimizer or rank-smallness. -/
theorem exists_effect_optimizer_fractional_eigenvalue_unique
    (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi : ℝ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1)
    (hcomp : G0 * tau * G1 = 0) (hxi : 0 ≤ xi) :
    ∃ E : Matrix H H ℂ, ∃ hE : Effect E,
      X tau G0 G1 E≤xi ∧
      (∀ F : Matrix H H ℂ, Effect F → X tau G0 G1 F≤xi →
        Y tau B0 B1 F≤Y tau B0 B1 E) ∧
      (∀ i j, 0<effectEigenvalues E hE i →
        effectEigenvalues E hE i<1 →
        0<effectEigenvalues E hE j →
        effectEigenvalues E hE j<1 → i=j) ∧
      (sandwich tau E).rank+(tau-sandwich tau E).rank≤Fintype.card H+1 := by
  obtain ⟨E,hE,hb,hm,hap,hr⟩ := exists_almostProjective_effect tau G0 G1 B0 B1 xi
    htau hG0 hG1 hcomp hxi
  refine ⟨E,hE,hb,hm,fractional_eigenvalue_unique E hE hr,?_⟩
  rw [←sandwich_complement tau E htau]
  have h0 : (sandwich tau E).rank≤E.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have h1 : (sandwich tau (1-E)).rank≤(1-E).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  omega

end C149.ComparisonEigenvalueCount
