/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.CommonPole
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import LeanPool.C179Clock.C179KummerCore.PowerPhases
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Tactic.FinCases

/-! DRE8 §4, nondegenerate binary bilinear irreducibility and common root-of-unity
factors. The matrix variable is the coefficient matrix of xᵀAy, so it differs
from the actual deck matrix by the fixed invertible determinant pairing. -/

@[expose] public section


namespace A62U5.Verify
open MvPolynomial Matrix
open scoped BigOperators
noncomputable section
/-- Polynomials in two source and two receiver variables. -/
abbrev Poly4 (F : Type*) [CommRing F] := MvPolynomial (Fin 2 ⊕ Fin 2) F
/-- Two-by-two matrices over the coefficient type. -/
abbrev Mat2 (F : Type*) := Matrix (Fin 2) (Fin 2) F
variable {F : Type*} [Field F]
/-- Substitute the matrix action on the receiver variables and fix the source variables. -/
def yChange (G : Mat2 F) : Poly4 F →ₐ[F] Poly4 F :=
  aeval (Sum.elim (fun i => X (Sum.inl i))
    (fun i => ∑ j, C (G i j) * X (Sum.inr j)))

theorem yChange_comp (G H : Mat2 F) : (yChange G).comp (yChange H) = yChange (H*G) := by
  apply MvPolynomial.algHom_ext
  rintro (i|i)
  · simp [yChange]
  · simp [yChange,Matrix.mul_apply,Fin.sum_univ_two]
    ring

theorem yChange_one : yChange (1 : Mat2 F) = AlgHom.id F (Poly4 F) := by
  apply MvPolynomial.algHom_ext
  rintro (i|i)
  · simp [yChange]
  · simp [yChange,Matrix.one_apply]

/-- The receiver-variable substitution equivalence for a matrix of nonzero determinant. -/
def yEquiv (G : Mat2 F) (hg : G.det ≠ 0) : Poly4 F ≃ₐ[F] Poly4 F :=
  AlgEquiv.ofAlgHom (yChange G) (yChange G⁻¹)
    (by rw [yChange_comp,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),yChange_one])
    (by rw [yChange_comp,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),yChange_one])

/-- The coefficient vector with a unit weight on each of the two diagonal monomials. -/
def coeffOnes : Fin 2 →₀ F := Finsupp.single 0 1 + Finsupp.single 1 1
/-- The bilinear dot-product polynomial in the two pairs of variables. -/
def dotForm : Poly4 F := sumSMulXSMulY coeffOnes

theorem dotForm_irreducible : Irreducible (dotForm : Poly4 F) := by
  apply irreducible_sumSMulXSMulY
  · exact ⟨0,by simp [coeffOnes,Finsupp.mem_support_iff],1,by simp
    [coeffOnes,Finsupp.mem_support_iff],by decide⟩
  · intro r hr
    have h := hr 0
    simpa [coeffOnes] using h

/-- The bilinear polynomial obtained by applying the matrix to the receiver variables. -/
def bilinear (G : Mat2 F) : Poly4 F := yChange G dotForm

theorem bilinear_explicit (G : Mat2 F) : bilinear G =
    X (.inl 0) * (C (G 0 0)*X (.inr 0) + C (G 0 1)*X (.inr 1)) +
    X (.inl 1) * (C (G 1 0)*X (.inr 0) + C (G 1 1)*X (.inr 1)) := by
  simp [bilinear,yChange,dotForm,coeffOnes,sumSMulXSMulY,Fin.sum_univ_two]

theorem bilinear_irreducible (G : Mat2 F) (hg : G.det ≠ 0) : Irreducible (bilinear G) :=
  (MulEquiv.irreducible_iff (yEquiv G hg).toMulEquiv).mpr dotForm_irreducible

theorem bilinear_sub_smul (G H : Mat2 F) (z : F) :
    bilinear (G-z • H) = bilinear G-C z*bilinear H := by
  simp [bilinear_explicit,Matrix.sub_apply,Matrix.smul_apply]
  ring

/-- A prime common to all power differences divides one *phase* factor per
difference. It is the same prime even at singular numerical evaluations. -/
theorem select_phase_factor {A I : Type*} [CommRing A] [IsDomain A] (N : ℕ) (hN : 0 < N)
    (z : A) (hz : IsPrimitiveRoot z N) (u v : I → A) {p : A} (hp : Prime p)
    (h : ∀ i, p ∣ u i ^ N - v i ^ N) :
    ∀ i, ∃ phase : A, phase^N=1 ∧ p ∣ u i - phase*v i := by
  classical
  intro i
  have hi := h i
  rw [C179KummerCore.PowerPhases.domain_identity _ _ hN hz] at hi
  obtain ⟨phase,hm,hd⟩ := (hp.dvd_finsetProd_iff _).mp hi
  exact ⟨phase, (Polynomial.mem_nthRootsFinset hN _).mp hm, hd⟩
/-- Read off a matrix coefficient by evaluating the two spinors on basis rays. -/
def basisPair (i j : Fin 2) : (Fin 2 ⊕ Fin 2) → F :=
  Sum.elim (fun k => if k=i then 1 else 0) (fun k => if k=j then 1 else 0)

theorem eval_basisPair (G : Mat2 F) (i j : Fin 2) : eval (basisPair i j) (bilinear G) = G i j := by
  fin_cases i <;> fin_cases j <;> simp [bilinear_explicit,basisPair]

/-- Under nonsingularity for all scalar phases, a prime shared by all power
differences forces all selected adjacent matrix differences to lie on ONE
matrix line. No factor or phase is inferred from sampling. -/
theorem common_phase_matrix_line {I : Type*} (i₀ : I) (K : ℕ) (hK : 0 < K)
    (root : F) (hroot : IsPrimitiveRoot root K) (G H : I → Mat2 F)
    (hnonsing : ∀ i (ζ : F), ζ ^ K = 1 → (G i - ζ • H i).det ≠ 0)
    {p : Poly4 F} (hp : Prime p)
    (hd : ∀ i, p ∣ (bilinear (G i)) ^ K - (bilinear (H i)) ^ K) :
    ∃ M : Mat2 F, M.det ≠ 0 ∧ ∀ i, ∃ ζ t : F, ζ^K=1 ∧ t ≠ 0 ∧ G i-ζ • H i = t • M := by
  classical
  have hpr : IsPrimitiveRoot (C root : Poly4 F) K := hroot.map_of_injective (C_injective _ _)
  have hpick := select_phase_factor K hK _ hpr (fun i => bilinear (G i)) (fun i => bilinear (H i))
    hp hd
  have hsel (i : I) : ∃ z : F, z^K=1 ∧ Associated p (bilinear (G i-z • H i)) := by
    obtain ⟨w,hw,hdw⟩ := hpick i
    have hwu : IsUnit w := (isUnit_pow_iff hK.ne').mp (hw ▸ isUnit_one)
    obtain ⟨z,_,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hwu
    have hz : z^K=1 := (C_injective _ F) (by simpa using hw)
    rw [←bilinear_sub_smul] at hdw
    exact ⟨z,hz,hp.irreducible.associated_of_dvd (bilinear_irreducible _ (hnonsing i z hz)) hdw⟩
  choose z hz ha using hsel
  let M := G i₀-z i₀ • H i₀
  refine ⟨M,hnonsing _ _ (hz i₀),?_⟩
  intro i
  obtain ⟨c,hc⟩ := (ha i₀).symm.trans (ha i)
  obtain ⟨t,htu,ht⟩ := isUnit_iff_eq_C_of_isReduced.mp c.isUnit
  refine ⟨z i,t,hz i,htu.ne_zero,?_⟩
  ext a b
  have hh := congrArg (fun q : Poly4 F => eval (basisPair a b) q) hc
  rw [ht, map_mul,eval_basisPair,eval_basisPair,eval_C] at hh
  simpa [M,mul_comm] using hh.symm
end


end A62U5.Verify
